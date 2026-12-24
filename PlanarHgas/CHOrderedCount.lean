import PlanarHgas.CHOrdered
import PlanarHgas.Gap

/-! Encode the tuple of factors by one integer in base N+1. A digit
less than two contributes zero, excluding the code at every positive target. -/
namespace PlanarHgas.CHR
open Finset

def factorDigit (a : ℕ) := if 2 ≤ a then a else 0

def digitProduct (N k i : ℕ) :=
  ∏ j ∈ range k, factorDigit ((i / (N+1)^j) % (N+1))

theorem digitProduct_succ (N k i : ℕ) :
    digitProduct N (k+1) i = factorDigit (i % (N+1)) * digitProduct N k (i/(N+1)) := by
  simp only [digitProduct,prod_range_succ',pow_zero,Nat.div_one,Nat.div_div_eq_div_mul,
    pow_succ' (N+1)]
  exact mul_comm _ _

theorem ordered_count {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) (k : ℕ) :
    ordered n k =
      ∑ i ∈ range ((N+1)^k), if digitProduct N k i = n then 1 else 0 := by
  induction k generalizing n with
  | zero => simp [ordered_zero,digitProduct,eq_comm]
  | succ k ih =>
    rw [ordered_succ hN,pow_succ]
    simp only [digitProduct_succ]
    rw [BitModel.paired_sum ((N+1)^k) (N+1) (fun j a =>
      if factorDigit a * digitProduct N k j = n then (1:ℕ) else 0)]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases ha : 2 ≤ a
    · rw [factorDigit,if_pos ha]
      by_cases hd : a ∣ n
      · have he (z : ℕ) : a*z = n ↔ z = n/a := by
          conv_rhs => rw [← Nat.mul_right_inj (a := a) (by omega : a ≠ 0),Nat.mul_div_cancel' hd]
        rw [if_pos ⟨ha,hd⟩,ih (Nat.div_pos (Nat.le_of_dvd hn hd) (by omega))
          ((Nat.div_le_self ..).trans hN)]
        simp only [he]
      · have he (z : ℕ) : a*z ≠ n := fun h => hd ⟨z,h.symm⟩
        simp [hd,he]
    · simp [factorDigit,ha,hn.ne]

end PlanarHgas.CHR

namespace PlanarHgas.BitModel
open CHR Finset

variable {A : Type} [Width A] [HasFuel A] {a b k : A → ℕ}

theorem FP.npow (ha : FP a) (hk : Small k) : FP (fun x => (a x)^(k x)) := by
  obtain ⟨p,hp⟩ := hk.bound
  exact (nat_prod_fp.comp (hk.fp.replicate ha p hp)).congr (fun _ => by
    rw [List.prod_replicate])

omit [HasFuel A] in
theorem FP.factorDigit (ha : FP a) : FP (fun x => CHR.factorDigit (a x)) := by
  apply (((FP.const 2).nle ha).cond ha (.const 0)).congr
  simp [CHR.factorDigit]

theorem FP.digitProduct (ha : FP a) (hk : Small k) (hb : FP b) :
    FP (fun x => CHR.digitProduct (a x) (k x) (b x)) := by
  have h := (ha.comp (FP.id (A := A × ℕ)).fst).nadd (.const 1)
  have hj := Small.cap FP.id.snd (hk.compFP (FP.id (A := A × ℕ)).fst)
  have ht := (((hb.comp FP.id.fst).ndiv (h.npow hj)).nmod h).factorDigit
  apply (nat_prod_fp.comp (hk.rangeList.mapWith ht)).congr
  intro x
  rw [← List.prod_toFinset _ List.nodup_range,List.toFinset_range]
  apply Finset.prod_congr rfl
  intro j hj
  rw [min_eq_left (mem_range.mp hj).le]

end PlanarHgas.BitModel
