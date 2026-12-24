import PlanarHgas.MajorityDistance
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Replacing a high fan-in disjunction by a low-degree function.
Choose one linear combination at a time to halve the remaining
disagreements, keeping the zero inputs fixed. -/
namespace PlanarHgas.Circuits.Lower
open Finset
variable {n d : ℕ}

def missed (s : Finset (Cube n)) (p : Fn n) := s.filter (fun x => p x = 0)

theorem missed_add (s : Finset (Cube n)) (p q : Fn n) :
    (missed s p).card + (missed s (p+q)).card + (missed s q).card =
      2 * (missed (missed s q) p).card + s.card := by
  have hb (P : Cube n → Prop) [DecidablePred P] :
      (s.filter P).card = ∑ x ∈ s, if P x then 1 else 0 := by simp
  unfold missed
  rw [filter_filter,hb,hb,hb,hb,← sum_add_distrib,← sum_add_distrib,
    mul_sum,show s.card = ∑ _x ∈ s, 1 from by simp,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.add_apply]
  rcases bit_cases (p x) with h|h <;> rcases bit_cases (q x) with k|k <;>
    simp [h,k,show (1:Bit)+1=0 by decide]

variable {ι : Type} {v : ι → Fn n}

theorem halve (hv : ∀ i, Low d (v i)) (t : Finset ι) (s : Finset (Cube n))
    (hs : ∀ x ∈ s, ∃ i ∈ t, v i x ≠ 0) :
    ∃ p : Fn n, Low d p ∧ (∀ x, (∀ i, v i x = 0) → p x = 0) ∧
      2 * (missed s p).card ≤ s.card := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty =>
    have hz : s = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      simpa using hs x hx)
    exact ⟨0,.zero,fun _ _ => rfl,by simp [hz,missed]⟩
  | insert i t _ ih =>
    have ht (x) (hx : x ∈ missed s (v i)) : ∃ j ∈ t, v j x ≠ 0 := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨j,hj,hne⟩ := hs x h₁
      exact ⟨j,(mem_insert.mp hj).resolve_left (by rintro rfl; contradiction),hne⟩
    obtain ⟨p,hp,hz,hb⟩ := ih _ ht
    have he := missed_add s p (v i)
    by_cases h : 2 * (missed s p).card ≤ s.card
    · exact ⟨p,hp,hz,h⟩
    exact ⟨p+v i,hp.add (hv i),fun x hx => by simp [hz x hx,hx],by omega⟩


theorem amplify [Fintype ι] (hv : ∀ i, Low d (v i)) (r : ℕ) :
    ∃ (p : Fn n) (s : Finset (Cube n)), Low (r*d) p ∧
      (∀ x, (∀ i, v i x = 0) → p x = 1) ∧
      (∀ x, x ∉ s → (∃ i, v i x ≠ 0) → p x = 0) ∧
      (∀ x ∈ s, ∃ i, v i x ≠ 0) ∧ 2^r * s.card ≤ 2^n := by
  classical
  induction r with
  | zero =>
    let s := univ.filter fun x : Cube n => ∃ i, v i x ≠ 0
    refine ⟨1,s,.one,fun _ _ => rfl,?_,fun x hx => (mem_filter.mp hx).2,?_⟩
    · exact fun x hx h => (hx (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
    · simpa [Cube] using card_le_univ s
  | succ r ih =>
    obtain ⟨p,s,hp,h1,h0,hs,hr⟩ := ih
    obtain ⟨q,hq,hz,hb⟩ := halve hv univ s (fun x hx => by simpa using hs x hx)
    refine ⟨p*(1+q),missed s q,?_,?_,?_,fun x hx => hs x (mem_filter.mp hx).1,?_⟩
    · rw [Nat.succ_mul]; exact hp.mul hq.flip
    · intro x hx
      simp [h1 x hx,hz x hx]
    · intro x hx he
      by_cases hm : x ∈ s
      · have hq1 := (bit_cases (q x)).resolve_left
          (fun h => hx (mem_filter.mpr ⟨hm,h⟩))
        simp [hq1,show (1:Bit)+1=0 by decide]
      · simp [h0 x hm he]
    · rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ hb).trans hr

end PlanarHgas.Circuits.Lower
