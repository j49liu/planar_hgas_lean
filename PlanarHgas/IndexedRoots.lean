import PlanarHgas.FPDenseLabel
import PlanarHgas.FPAlgebraic

/-! One layer of real root gates followed by a linear form, as in Remark 7.7.
The gates index distinct real roots in increasing order, starting at one. -/

namespace PlanarHgas.IndexedRoots

open BitModel DenseRat Polynomial BitWords

abbrev Gate := ℚ × List ℤ × ℤ

def selects (g : Gate) (x : ℝ) : Prop :=
  let p := poly (asRat g.2.1)
  x ∈ p.roots.toFinset ∧ g.2.2 = 1 + ((p.roots.toFinset.filter (· < x)).card : ℤ)

theorem unique {g : Gate} {x y : ℝ} (hx : selects g x) (hy : selects g y) : x = y := by
  have mono {a b : ℝ} (ha : selects g a) (hb : selects g b) (hlt : a < b) : False := by
    let s := (poly (asRat g.2.1)).roots.toFinset
    have h : s.filter (· < a) ⊂ s.filter (· < b) := by
      refine ⟨fun z hz => ?_,fun h => ?_⟩
      · obtain ⟨hz,hl⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hz,hl.trans hlt⟩
      · exact lt_irrefl a (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨ha.1,hlt⟩))).2
    have hc := Finset.card_lt_card h
    dsimp [s] at hc
    have := ha.2.symm.trans hb.2
    omega
  exact le_antisymm (not_lt.mp (mono hy hx)) (not_lt.mp (mono hx hy))

def gate (t : Summand) : Gate :=
  (t.1,t.2.1,1 + Sturm.positive (asRat t.2.1) [t.2.2.1,-1] / 4)

theorem gate_selects {t : Summand} {x : ℝ} (hx : (labelOf t).represents x) :
    selects (gate t) x := by
  let f := poly (asRat t.2.1)
  simp only [labelOf,RootLabel.represents,cast_intPoly] at hx
  have hf : f ≠ 0 := fun h => hx.2.1 (by change f.eval _ = _; rw [h,eval_zero])
  have he : (f.roots.toFinset.filter (fun z => 0 < (poly [t.2.2.1,-1]).eval z)) =
      f.roots.toFinset.filter (· < x) := by
    ext y
    rw [Finset.mem_filter,Finset.mem_filter]
    refine and_congr_right fun hy => ?_
    have hr : f.eval y = 0 := (mem_roots hf).mp (Multiset.mem_toFinset.mp hy)
    have hv : (poly [t.2.2.1,-1]).eval y = (t.2.2.1:ℝ) - y := by
      simp [poly_cons]; ring
    rw [hv,sub_pos]
    refine ⟨fun hl => hl.trans hx.1.1,fun hl => ?_⟩
    rcases lt_trichotomy y (t.2.2.1:ℝ) with h|h|h
    · exact h
    · subst y; exact False.elim (hx.2.1 hr)
    · exact False.elim (hl.ne (hx.2.2.2.2 y ⟨h,hl.trans hx.1.2⟩ hr))
  refine ⟨Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hx.2.2.2.1),?_⟩
  dsimp only [gate]
  rw [Sturm.positive_spec hf,he]
  unfold f
  omega

def value (b : ℚ) : List Gate → ℝ → Prop
  | [], x => x = (b : ℝ)
  | g :: gs, x => ∃ y z : ℝ, selects g y ∧ value b gs z ∧ x = (g.1 : ℝ)*y + z

theorem value_iff (b : ℚ) (ts : List Summand) (hv : checks ts = true) (x : ℝ) :
    value b (ts.map gate) x ↔ (algInput b ts).hasValue x := by
  induction ts generalizing x with
  | nil => exact (value_nil b x).symm
  | cons t ts ih =>
    rcases t with ⟨c,a,l,r⟩
    rw [checks,Bool.and_eq_true,validLabel_spec] at hv
    obtain ⟨y,hy⟩ := hv.1
    let t : Summand := (c,a,l,r)
    have ht : (labelOf t).represents y := hy
    have he (z : ℝ) : selects (gate t) z ↔ (labelOf t).represents z := by
      refine ⟨fun h => ?_,gate_selects⟩
      rwa [unique h (gate_selects ht)]
    rw [List.map_cons,value,value_cons]
    simp_rw [show ∀ z, selects (gate (c,a,l,r)) z ↔ (labelOf (c,a,l,r)).represents z from he,
      ih hv.2]
    rfl

def compile (w : Word) : ℚ × List Gate :=
  match readAlg w with
  | none => (0,[])
  | some (b,ts) => if checks ts then (b,ts.map gate) else (0,[])

theorem compile_spec (w : Word) :
    algsum w ↔ ∃ x < 0, value (compile w).1 (compile w).2 x := by
  unfold algsum compile
  cases hr : readAlg w with
  | none => simp [value]
  | some t =>
    obtain ⟨b,ts⟩ := t
    by_cases h : checks ts = true
    · simp [h,value_iff b ts h,AlgSum.accepts]
    · have hn := mt (checks_iff b ts).mpr h
      simp [h,value,AlgSum.accepts,not_exists.mp hn]

theorem gate_fp : FP gate := by
  have hf : FP asRat := FP.id.incl.map
  have hw : FP (fun t : Summand => [t.2.2.1,-1]) := FP.id.snd.snd.fst.cons (.const [-1])
  have hi := (positive_fp.comp ((hf.comp FP.id.snd.fst).pair hw)).idiv (.const 4)
  exact FP.id.fst.pair (FP.id.snd.fst.pair ((FP.const 1).iadd hi))

theorem compile_fp : FP compile := by
  have h : FP (fun t : ℚ × List Summand =>
      if checks t.2 then (t.1,t.2.map gate) else ((0:ℚ),[])) :=
    (checks_fp.comp FP.id.snd).cond (FP.id.fst.pair (gate_fp.map.comp FP.id.snd)) (.const _)
  apply (readAlg_fp.option (.const (0,[])) (h.comp FP.id.snd)).congr
  intro w
  unfold compile
  cases readAlg w <;> rfl

end PlanarHgas.IndexedRoots
