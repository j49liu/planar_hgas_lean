import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Low-degree functions on the Boolean cube

A point is the set of positions with value one. A square-free monomial
on S is its subset indicator. Products take unions, so this description
keeps the degree bound after multilinearization.
-/
namespace PlanarHgas.Circuits.Lower
open Finset
abbrev Cube (n : ℕ) := Finset (Fin n)
abbrev Bit := ZMod 2
abbrev Fn (n : ℕ) := Cube n → Bit

variable {n d e : ℕ}

def mono (s : Cube n) : Fn n := fun x => if s ⊆ x then 1 else 0

inductive Low (d : ℕ) : Fn n → Prop
  | zero : Low d 0
  | mon (s : Cube n) (h : s.card ≤ d) : Low d (mono s)
  | add {f g} (hf : Low d f) (hg : Low d g) : Low d (f+g)

variable {f g : Fn n}

theorem Low.one : Low d (1 : Fn n) := by
  simpa [mono,Pi.one_def] using Low.mon (d := d) (∅ : Cube n) (by simp)

theorem Low.weaken (hf : Low d f) (h : d ≤ e) : Low e f := by
  induction hf with
  | zero => exact .zero
  | mon s hs => exact .mon _ (hs.trans h)
  | add _ _ ih jh => exact ih.add jh

theorem Low.mul (hf : Low d f) (hg : Low e g) : Low (d+e) (f*g) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih jh => rw [add_mul]; exact ih.add jh
  | mon s hs =>
    induction hg with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ ih jh => rw [mul_add]; exact ih.add jh
    | mon t ht =>
      have he : mono s * mono t = mono (s ∪ t) := by
        funext x
        by_cases h : s ⊆ x <;> simp [mono,union_subset_iff,h]
      rw [he]
      exact .mon _ ((card_union_le s t).trans (Nat.add_le_add hs ht))

theorem Low.sum {ι : Type} (s : Finset ι) {v : ι → Fn n} (h : ∀ i, Low d (v i)) :
    Low d (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem Low.scale (hf : Low d f) (a : Bit) : Low d (fun x => a * f x) := by
  rcases bit_cases a with rfl|rfl
  · simpa using (Low.zero (n := n) (d := d))
  · simpa using hf

theorem Low.flip (hf : Low d f) : Low d (1 + f) := Low.one.add hf

theorem Low.reflect (hf : Low d f) : Low d (fun x => f xᶜ) := by
  induction hf with
  | zero => exact .zero
  | add _ _ ih jh => exact ih.add jh
  | mon s hs =>
    suffices ∀ t : Cube n, Low t.card (fun x => mono t xᶜ) from (this s).weaken hs
    intro t
    induction t using Finset.induction_on with
    | empty => simpa [mono,Pi.one_def] using (Low.one (n := n) (d := 0))
    | insert i s hi ih =>
      have he : (fun x => mono (insert i s) xᶜ) =
          (fun x => mono s xᶜ) * (1 + mono {i}) := by
        funext x
        by_cases hm : i ∈ x
        · simp [mono,insert_subset_iff,hm,show (1:Bit)+1=0 by decide]
        · simp [mono,insert_subset_iff,hm]
      rw [he,card_insert_of_notMem hi]
      exact ih.mul (Low.mon _ (by simp)).flip


theorem Low.sum_zero (hf : Low d f) {x : Cube n} (hx : d < x.card) :
    ∑ y ∈ x.powerset, f y = 0 := by
  induction hf with
  | zero => simp
  | add _ _ ih jh => simp [sum_add_distrib,ih,jh]
  | mon t ht =>
    by_cases h : t ⊆ x
    · have he : x.powerset.filter (fun y => t ⊆ y) = Icc t x := by
        ext y
        simp [and_comm]
      unfold mono
      rw [← sum_filter,he,sum_const,card_Icc_finset h,nsmul_eq_mul,Nat.cast_pow]
      have hk : x.card - t.card ≠ 0 := by omega
      rw [show ((2 : ℕ) : Bit) = 0 by decide,zero_pow hk,zero_mul]
    · apply sum_eq_zero
      intro y hy
      exact if_neg (fun hty => h (hty.trans (mem_powerset.mp hy)))

theorem Low.vanish (hf : Low d f) (h : ∀ x : Cube n, x.card ≤ d → f x = 0) (x : Cube n) :
    f x = 0 := by
  induction x using Finset.strongInductionOn with
  | _ x ih =>
    by_cases hx : x.card ≤ d
    · exact h x hx
    · have hs := hf.sum_zero (lt_of_not_ge hx)
      rw [sum_eq_single_of_mem x (mem_powerset.mpr Subset.rfl)] at hs
      · exact hs
      · intro y hy hne
        exact ih y (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hy,hne⟩)

end PlanarHgas.Circuits.Lower
