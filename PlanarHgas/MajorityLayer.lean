import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A layer near the middle of the cube. The number of input bits
is polynomial in the number of rounds used at each gate. -/
namespace PlanarHgas.Circuits.Lower
open Finset Filter Polynomial

private theorem ratio {k s t n : ℕ} (hn : n = 2*(k+s)) (hk : 4*s*s ≤ k) (ht : t ≤ s) :
    s * n.choose (k+t) ≤ (s+t)*n.choose k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : (s+t) * (n-(k+t)) ≤ (s+(t+1))*(k+t+1) := by
      calc
        _ ≤ (s+t)*(k+2*s) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (s+t)*k + 4*s*s := by nlinarith
        _ ≤ (s+t)*k + k := Nat.add_le_add_left hk _
        _ = (s+(t+1))*k := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (k+t))
    rw [Nat.add_succ, mul_assoc s, Nat.choose_succ_right_eq, ← mul_assoc]
    calc
      _ ≤ (s+t) * n.choose k * (n-(k+t)) :=
        Nat.mul_le_mul_right _ (ih (by omega))
      _ ≤ _ := by
        rw [mul_right_comm,mul_right_comm (s + t.succ)]
        exact Nat.mul_le_mul_right _ h

theorem layer_bound {k s n : ℕ} (hn : n = 2*(k+s)) (hk : 4*s*s ≤ k) (hs : 0 < s) :
    2^n ≤ (n+1)*2*n.choose k := by
  have h : n.choose (n/2) ≤ 2*n.choose k := by
    rw [show n/2 = k+s by omega]
    apply Nat.le_of_mul_le_mul_left _ hs
    exact (ratio hn hk (le_refl s)).trans_eq (by ring)
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _i ∈ range (n+1), 2*n.choose k :=
      sum_le_sum (fun i _ => (Nat.choose_le_middle i n).trans h)
    _ = _ := by rw [sum_const,card_range,smul_eq_mul,mul_assoc]

theorem exp_dominates (p : ℕ[X]) : ∃ r : ℕ, 1 ≤ r ∧ p.eval r < 2^r := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt p.natDegree
    (by norm_num : (1:ℝ) < 2)).const_mul ((p.eval 1 : ℕ) : ℝ)
  rw [mul_zero] at ht
  obtain ⟨r,hr,h⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  refine ⟨r,hr,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  have hh : p.eval 1 * r^p.natDegree < 2^r := by exact_mod_cast h
  refine lt_of_le_of_lt ?_ hh
  rw [eval_eq_sum_range,eval_eq_sum_range,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [one_pow,mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (Nat.le_of_lt_succ (mem_range.mp hi)))

end PlanarHgas.Circuits.Lower
