import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-! A finite Dirichlet logarithm computes the scaled prime indicator
away from perfect powers. Each convolution coefficient counts ordered
factors greater than one. -/
namespace PlanarHgas.CHR
open Finset ArithmeticFunction

private def factor : ArithmeticFunction ℕ := ⟨fun n => if 2 ≤ n then 1 else 0,rfl⟩

def ordered (n k : ℕ) := (factor^k) n

theorem ordered_zero (n : ℕ) : ordered n 0 = if n = 1 then 1 else 0 := by
  rw [ordered,pow_zero,one_apply]

theorem ordered_succ {n N : ℕ} (h : n ≤ N) (k : ℕ) :
    ordered n (k+1) = ∑ a ∈ range (N+1), if 2 ≤ a ∧ a ∣ n then ordered (n/a) k else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [ordered]
  rw [ordered,pow_succ',ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => factor a * (factor ^ k) b)]
  let f (a : ℕ) := if 2 ≤ a ∧ a ∣ n then ordered (n/a) k else 0
  trans ∑ a ∈ n.divisors, f a
  · apply sum_congr rfl
    intro a ha
    simp [factor,f,ordered,(Nat.mem_divisors.mp ha).1]
  · apply sum_subset
    · intro a ha
      exact mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.mem_divisors.mp ha).1).trans h))
    · intro a _ ha
      have hd : ¬a ∣ n := fun h => ha (Nat.mem_divisors.mpr ⟨h,hn⟩)
      simp [f,hd]

theorem ordered_eq_zero {n k : ℕ} (h : n < 2^k) : ordered n k = 0 := by
  induction k generalizing n with
  | zero => rw [ordered_zero,if_neg (by rw [pow_zero] at h; omega)]
  | succ k ih =>
    rw [ordered_succ (le_refl n)]
    apply sum_eq_zero
    intro a _
    split
    · next ha =>
        apply ih
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [pow_succ] at h
        exact h.trans_le (Nat.mul_le_mul_left _ ha.1)
    · rfl

noncomputable section

private def F : ArithmeticFunction ℝ := factor

private theorem F_pow (n k : ℕ) : (F ^ k) n = (ordered n k : ℝ) := by
  have he : ((factor ^ k : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) = F^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ,natCoe_mul,ih]; rfl
  rw [← he]
  rfl

private theorem zeta_eq : (zeta : ArithmeticFunction ℝ) = 1 + F := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [F,factor]
  · simp [F,factor]

private theorem pmul_log (f g : ArithmeticFunction ℝ) :
    (f*g).pmul log = (f.pmul log)*g + f*(g.pmul log) := by
  ext n
  rw [pmul_apply,mul_apply,Finset.sum_mul,add_apply,mul_apply,mul_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  obtain ⟨he,hne⟩ := Nat.mem_divisorsAntidiagonal.mp ha
  have h₁ : a.1 ≠ 0 := fun h => hne (by rw [← he,h,zero_mul])
  have h₂ : a.2 ≠ 0 := fun h => hne (by rw [← he,h,mul_zero])
  rw [pmul_apply,pmul_apply,log_apply,log_apply,log_apply,← he,Nat.cast_mul,
    Real.log_mul (by exact_mod_cast h₁) (by exact_mod_cast h₂)]
  ring

private theorem F_log : F.pmul log = log := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [log_apply]
  · simp [F,factor]

private theorem pow_log (i : ℕ) :
    (F^(i+1)).pmul log = ((i:ℝ)+1) • (F^i * log) := by
  induction i with
  | zero => simp [F_log]
  | succ i ih =>
    rw [pow_succ F (i+1),pmul_log,ih,F_log,smul_mul_assoc,
      mul_right_comm (F^i) log F,← pow_succ,Nat.cast_succ]
    simp only [add_smul,one_smul]

private theorem split (f : ArithmeticFunction ℝ) (i n : ℕ) :
    (F^i * ((zeta : ArithmeticFunction ℝ)*f)) n =
      (F^i * f) n + (F^(i+1) * f) n := by
  rw [zeta_eq,← mul_assoc,mul_add,mul_one,← pow_succ,add_mul,add_apply]

private theorem telescope (f : ArithmeticFunction ℝ) (n L : ℕ) :
    ∑ i ∈ range L, (-1:ℝ)^i * (F^i * ((zeta : ArithmeticFunction ℝ)*f)) n =
      f n - (-1:ℝ)^L * (F^L * f) n := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,ih,split,pow_succ (-1:ℝ)]
    ring

private theorem finite_inverse {n L : ℕ} (hL : n.size ≤ L) (f : ArithmeticFunction ℝ) :
    ∑ i ∈ range L, (-1:ℝ)^i * (F^i * ((zeta : ArithmeticFunction ℝ)*f)) n = f n := by
  have he : (F^L * f) n = 0 := by
    rw [mul_apply]
    apply sum_eq_zero
    intro a ha
    obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp ha
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (show a.1 ∣ n from ⟨a.2,he.symm⟩)
    rw [F_pow,ordered_eq_zero (hle.trans_lt (Nat.size_le.mp hL)),Nat.cast_zero,zero_mul]
  rw [telescope,he,mul_zero,sub_zero]

theorem ordered_moebius {n L : ℕ} (hL : n.size ≤ L) :
    (∑ i ∈ range L, (-1:ℤ)^i * ordered n i) = moebius n := by
  have h := finite_inverse hL (moebius : ArithmeticFunction ℝ)
  simp only [coe_zeta_mul_coe_moebius,mul_one,F_pow,intCoe_apply] at h
  exact_mod_cast h

theorem ordered_log {n L : ℕ} (hL : n.size ≤ L) :
    ((∑ i ∈ range L, (-1:ℤ)^i * (↑(L.factorial/(i+1)) : ℤ) * ordered n (i+1) : ℤ) : ℝ)
      * Real.log n = (L.factorial : ℝ) * vonMangoldt n := by
  have ht := finite_inverse hL vonMangoldt
  rw [zeta_mul_vonMangoldt] at ht
  rw [← ht,Int.cast_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hdiv : (↑(L.factorial/(i+1)) : ℝ) * ((i:ℝ)+1) = L.factorial := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_factorial (Nat.succ_pos i) (mem_range.mp hi))
  have hlog := congrArg (fun v : ArithmeticFunction ℝ => v n) (pow_log i)
  simp only [pmul_apply,F_pow,log_apply,smul_map,smul_eq_mul] at hlog
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  rw [mul_assoc _ (ordered n (i+1) : ℝ),hlog,← hdiv]
  ring

theorem ordered_prime {n L : ℕ} (hn : 2 ≤ n) (hL : n.size ≤ L)
    (hpow : ¬ ∃ a k : ℕ, 2 ≤ k ∧ a^k = n) :
    (∑ i ∈ range L, (-1:ℤ)^i * (↑(L.factorial/(i+1)) : ℤ) * ordered n (i+1)) =
      if n.Prime then (L.factorial:ℤ) else 0 := by
  have hpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ hpos.ne'
  rw [ordered_log hL]
  split
  · next hp => rw [vonMangoldt_apply_prime hp,Int.cast_natCast]
  · next hp =>
      have hne : ¬ IsPrimePow n := by
        intro he
        obtain ⟨p,k,hp',hk,hk'⟩ := (isPrimePow_nat_iff n).mp he
        by_cases h : k = 1
        · rw [h,pow_one] at hk'
          exact hp (hk' ▸ hp')
        exact hpow ⟨p,k,by omega,hk'⟩
      rw [vonMangoldt_eq_zero_iff.mpr hne,Int.cast_zero,mul_zero,zero_mul]

end
end PlanarHgas.CHR
