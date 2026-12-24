import PlanarHgas.FPIterate

/-! Polynomial-cost array operations. -/
namespace PlanarHgas.BitModel
open Polynomial List

variable {A B D : Type} [Width A] [Width B] [Width D]

theorem FP.getD {u : A → Option B} {b : A → B}
    (hu : FP u) (hb : FP b) : FP (fun x => (u x).getD (b x)) := by
  apply (hu.option hb FP.id.snd).congr
  intro x
  cases u x <;> rfl

theorem FP.nmin {f g : A → ℕ} (hf : FP f) (hg : FP g) :
    FP (fun x => min (f x) (g x)) := by
  apply ((hf.nle hg).cond hf hg).congr
  intro x
  simp [min_def]

theorem FP.ofFn [HasFuel A] {n : A → ℕ} {f : A × ℕ → B}
    (hn : FP n) (hf : FP f) (p : ℕ[X]) (hp : ∀ x, n x ≤ p.eval (bits x)) :
    FP (fun x => List.ofFn (fun i : Fin (n x) => f (x,i.val))) := by
  apply ((hn.range p hp).mapWith hf).congr
  intro x
  apply List.ext_getElem
  · simp
  · intros
    rw [List.getElem_ofFn,List.getElem_map,List.getElem_range]

omit [Width A] [Width B] [Width D] in
theorem zip_ofFn {n : ℕ} (a : Fin n → A) (b : Fin n → B) (f : A → B → D) :
    (List.ofFn a).zipWith f (List.ofFn b) = List.ofFn (fun i => f (a i) (b i)) := by
  apply List.ext_getElem
  · simp
  · intros
    rw [List.getElem_ofFn,List.getElem_zipWith,List.getElem_ofFn,List.getElem_ofFn]


theorem FP.zipWith [HasFuel A] [HasFuel B] [Inhabited A] [Inhabited B] {f : A → B → D}
    (hf : FP (fun t : A × B => f t.1 t.2)) :
    FP (fun t : List A × List B => t.1.zipWith f t.2) := by
  let n := fun t : List A × List B => min t.1.length t.2.length
  have hn : FP n := FP.id.fst.length.nmin FP.id.snd.length
  have hp (t : List A × List B) : n t ≤ (X : ℕ[X]).eval (bits t) := by
    rw [eval_X]
    exact (min_le_left ..).trans ((length_le _).trans (Nat.le_add_right ..))
  let read := fun t : (List A × List B) × ℕ =>
    f (t.1.1[t.2]?.getD default) (t.1.2[t.2]?.getD default)
  have hr : FP read := hf.comp
    (((FP.id.fst.fst.getElem? FP.id.snd).getD (.const default)).pair
      ((FP.id.fst.snd.getElem? FP.id.snd).getD (.const default)))
  apply ((hn.range X hp).mapWith hr).congr
  intro t
  apply List.ext_getElem
  · simp [n]
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range,List.getElem_zipWith]
    simp only [List.length_zipWith,lt_min_iff] at hj
    simp only [read,List.getElem?_eq_getElem hj.1,List.getElem?_eq_getElem hj.2,Option.getD_some]

end PlanarHgas.BitModel
