import PlanarHgas.FPWeightedChart

/-! Both axes and all four sign charts in the weighted reduction. -/
namespace PlanarHgas.BitModel
open Quasi.Input Polynomial

variable {A : Type} [Width A]

theorem FP.allFixed {B : Type} (l : List B) {f : A → B → Bool}
    (hf : ∀ b ∈ l, FP (fun x => f x b)) : FP (fun x => l.all (f x)) := by
  induction l with
  | nil => exact FP.const true
  | cons a l ih =>
    apply ((hf a List.mem_cons_self).and
      (ih (fun b hb => hf b (List.mem_cons_of_mem a hb)))).congr
    simp

def legal (x : Weighted) :=
  if (data x).Valid then x else ((1,1,0),[0,0],[0,0])

theorem legal_fp : FP legal := by
  apply (validWeight_fp.cond FP.id (.const ((1,1,0),[0,0],[0,0]))).congr
  simp [legal]

theorem legal_valid (x : Weighted) : (data (legal x)).Valid := by
  unfold legal
  split
  · assumption
  · decide

def countCap (x : Weighted) := 2*(data x).left.length+5

theorem cap_fp : FP (fun x => List.replicate (countCap x) ()) := by
  have h : FP countCap :=
    ((FP.const 2).nmul FP.id.snd.fst.length).nadd (.const 5)
  apply h.unary (C 2*X+C 5)
  rintro ⟨u,l,r⟩
  simp only [countCap,data,bits_pair,eval_add,eval_mul,eval_C,eval_X]
  have := length_le l
  omega


theorem charts_fp {f : Data → Form} (hf : FP (fun t => sparse (f (data t))))
    (hb : ∀ t, (data t).Valid → ∀ s u,
      (chart (data t).p s u (f (data t))).length ≤ countCap t)
    {s u : ℚ} (hs : s ∈ flags) (hu : u ∈ flags) :
    FP (fun t => chart (data (legal t)).p s u (f (data (legal t)))) := by
  have h := chartBounded_fp (List.mem_cons_of_mem 0 hs) (List.mem_cons_of_mem 0 hu)
  apply ((h.comp ((cap_fp.pair weightP_fp).pair hf)).comp legal_fp).congr
  intro t
  exact chartBounded_eq _ _ _ _ _ (by
    rw [List.length_replicate]; exact hb _ (legal_valid t) s u)

theorem tests_fp {f : Data → Form} (hf : FP (fun t => sparse (f (data t))))
    (hb : ∀ t, (data t).Valid → ∀ s u,
      (chart (data t).p s u (f (data t))).length ≤ countCap t) :
    FP (fun t => tests (data (legal t)).p (data (legal t)).angular (f (data (legal t)))) := by
  have ha (t : Weighted) (hv : (data t).Valid) (s u : ℚ) :
      (chart (data t).p s u (data t).angular).length ≤ countCap t :=
    (Data.size_bounds hv s u).2.1.trans (by unfold countCap; omega)
  unfold tests
  apply FP.allFixed
  intro s hs
  have h₀ : (0:ℚ) ∈ 0::flags := List.mem_cons_self
  have h := List.mem_cons_of_mem 0 hs
  have a := (angularForm_fp.axis hf h h₀).comp legal_fp
  have b := (angularForm_fp.axis hf h₀ h).comp legal_fp
  apply (a.and b).and
  apply FP.allFixed
  intro u hu
  exact negativeAtRoots_fp.comp ((charts_fp angularForm_fp ha hs hu).pair
    (charts_fp hf hb hs hu))


theorem rotates_fp : FP (fun t => (data (legal t)).rotates) :=
  tests_fp (f := fun _ => []) (.const []) (fun _ _ _ _ => Nat.zero_le _)

theorem goodRays_fp : FP (fun t => (data (legal t)).goodRays) :=
  tests_fp radialForm_fp (fun _ hv s u => (Data.size_bounds hv s u).2.2)

theorem weightedDegree_fp : FP (fun t => (data t).degree) :=
  (((weightP_fp.nadd weightQ_fp).nadd FP.id.fst.snd.snd).ndiv
    (weightP_fp.nmul weightQ_fp)).nsub (.const 1)

theorem output_fp : FP (fun t => BitWords.fieldBits (data (legal t)).output) := by
  have hn := (weightedDegree_fp.comp legal_fp).nadd (.const 1)
  have hp (t : Weighted) : (data (legal t)).degree + 1 ≤ (X+C 3 : ℕ[X]).eval (bits t) := by
    rw [eval_add,eval_X,eval_C]
    have h := (Data.size_bounds (legal_valid t) 0 0).1
    apply le_trans (Nat.add_le_add_right h 1)
    unfold legal
    split
    · change t.2.1.length + 1 ≤ bits t.1 + (bits t.2.1 + bits t.2.2) + 3
      have := length_le t.2.1
      omega
    · change 2+1 ≤ bits t + 3
      omega
  exact writeField_fp.comp ((weightedDegree_fp.comp legal_fp).pair
    ((hn.ofFn (((weightQ_fp.comp legal_fp).comp FP.id.fst).toRat.qmul
      ((((legal_fp.comp FP.id.fst).snd.fst.reverse).getElem? FP.id.snd).getD (.const 0)))
        (X+C 3) hp).pair
    (hn.ofFn (((weightP_fp.comp legal_fp).comp FP.id.fst).toRat.qmul
      ((((legal_fp.comp FP.id.fst).snd.snd.reverse).getElem? FP.id.snd).getD (.const 0)))
        (X+C 3) hp)))

end PlanarHgas.BitModel
