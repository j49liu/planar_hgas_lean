import PlanarHgas.FPWeightedForm
import PlanarHgas.FPReversePowers

/-! Weighted chart evaluation. The shift count is capped by the available
coefficient slots, with a separate proof that the cap is inactive. -/
namespace PlanarHgas.BitModel
open DenseRat DenseRat.Elimination DenseRat.Binary Polynomial Quasi.Input

theorem signPow_fp {s : ℚ} (hs : s ∈ 0::flags) : FP (signPow s) := by
  simp only [flags,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl
  · apply ((FP.id.neq (.const 0)).cond (.const 1) (.const 0)).congr
    intro n
    simp [signPow]
  · exact (FP.const 1).congr (by simp [signPow])
  · exact paritySign_fp.congr (fun n => (signPow_eq _ n).symm)

def scaled (s t : ℚ) (m : Mon) := m.1 * signPow s m.2.1 * signPow t m.2.2

theorem scaled_fp {s t : ℚ} (hs : s ∈ 0::flags) (ht : t ∈ 0::flags) :
    FP (scaled s t) :=
  (FP.id.fst.qmul ((signPow_fp hs).comp FP.id.snd.fst)).qmul
    ((signPow_fp ht).comp FP.id.snd.snd)

theorem sumPoly_fp : FP (fun xs : List Coefs => xs.foldr DenseRat.add []) := by
  apply FP.foldr add_fp (coefsCost (X+X+1))
  intro xs
  apply coefs_le
  simp only [eval_add,eval_X,eval_one]
  induction xs with
  | nil => exact Box.nil (by simp)
  | cons x l ih =>
    rw [List.foldr_cons,bits_cons]
    exact ((coefs_box le_rfl).add ih).mono (by omega)


abbrev ChartTerm := (List Unit × ℕ) × Mon

def monomialList (s t : ℚ) (x : ChartTerm) :=
  shift (min x.1.1.length (2*(x.2.2.2/x.1.2))) [scaled s t x.2]

theorem monomialList_fp {s t : ℚ} (hs : s ∈ 0::flags) (ht : t ∈ 0::flags) :
    FP (monomialList s t) := by
  have hn : FP (fun x : ChartTerm => min x.1.1.length (2*(x.2.2.2/x.1.2))) :=
    FP.id.fst.fst.length.nmin ((FP.const 2).nmul (FP.id.snd.snd.snd.ndiv FP.id.fst.snd))
  apply hn.shift (((scaled_fp hs ht).comp FP.id.snd).cons (.const [])) X
  rintro ⟨⟨l,p⟩,m⟩
  rw [eval_X,bits_pair,bits_pair]
  exact (min_le_left ..).trans ((length_le l).trans (by omega))

def chartBounded (s t : ℚ) (x : (List Unit × ℕ) × List Mon) :=
  (x.2.map (fun m => monomialList s t (x.1,m))).foldr DenseRat.add []

theorem chartBounded_fp {s t : ℚ} (hs : s ∈ 0::flags) (ht : t ∈ 0::flags) :
    FP (chartBounded s t) :=
  sumPoly_fp.comp (FP.id.snd.mapWith ((monomialList_fp hs ht).comp
    (FP.id.fst.fst.pair FP.id.snd)))


theorem chartBounded_eq (s t : ℚ) (p : ℕ) (l : List Unit) (f : Form)
    (h : (chart p s t f).length ≤ l.length) :
    chartBounded s t ((l,p),sparse f) = chart p s t f := by
  induction f with
  | nil => rfl
  | cons m f ih =>
    rw [chart,add_length,max_le_iff] at h
    have hj := h.1
    simp only [shift,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at hj
    change DenseRat.add (monomialList s t ((l,p),tuple m))
        (chartBounded s t ((l,p),sparse f)) = _
    rw [ih h.2,chart]
    simp only [monomialList,tuple,min_eq_right (show 2*(m.j/p) ≤ l.length by omega)]
    rfl

variable {A : Type} [Width A] {f : A → Form}

theorem FP.atPoint (hf : FP (fun x => sparse (f x))) {s t : ℚ}
    (hs : s ∈ 0::flags) (ht : t ∈ 0::flags) :
    FP (fun x => Quasi.Input.atPoint (f x) s t) := by
  apply (rationalSum_fp.comp ((scaled_fp hs ht).map.comp hf)).congr
  simp [sparse,tuple,scaled,Quasi.Input.atPoint,Function.comp_def]

theorem FP.axis {g : A → Form} (hf : FP (fun x => sparse (f x)))
    (hg : FP (fun x => sparse (g x))) {s t : ℚ}
    (hs : s ∈ 0::flags) (ht : t ∈ 0::flags) :
    FP (fun x => atAxis (f x) (g x) s t) := by
  apply (((hf.atPoint hs ht).qeq (.const 0)).not.or
    ((hg.atPoint hs ht).qlt (.const 0))).congr
  simp [atAxis,imp_iff_not_or]

end PlanarHgas.BitModel
