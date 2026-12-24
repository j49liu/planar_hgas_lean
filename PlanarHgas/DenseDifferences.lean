import PlanarHgas.DenseVieta
import Mathlib.Data.Nat.Choose.Sum

/-!
# Pairwise differences divided by twice the imaginary unit

The binomial theorem expresses the power sums over all ordered pairs
in terms of the original power sums. Odd powers cancel under exchange
of the indices. For even powers the denominator is a power of −4.
-/

namespace PlanarHgas.DenseRat

open Polynomial

/-- Binomial convolution for the scaled differences. -/
def differencePower (p : ℕ → ℚ) (k : ℕ) : ℚ :=
  if Even k then
    (∑ j ∈ Finset.range (k + 1), (-1) ^ (j + k) * p j * p (k - j) * k.choose j) /
      (-4) ^ (k / 2)
  else 0

variable {ι : Type*}

private theorem convolution (s : Finset ι) (f : ι → ℂ) (p : ℕ → ℚ) (k : ℕ)
    (hp : ∀ j ≤ k, (p j : ℂ) = ∑ i ∈ s, f i ^ j) :
    ((∑ j ∈ Finset.range (k + 1), (-1) ^ (j + k) * p j * p (k - j) * k.choose j : ℚ) : ℂ) =
      ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ k := by
  rw [Rat.cast_sum]
  simp_rw [sub_pow]
  conv_rhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := s) (t := Finset.range _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_natCast, hp j (by omega), hp (k - j) (Nat.sub_le _ _)]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem differencePower_spec (s : Finset ι) (f : ι → ℂ) (p : ℕ → ℚ) (k : ℕ)
    (hp : ∀ j ≤ k, (p j : ℂ) = ∑ i ∈ s, f i ^ j) :
    (differencePower p k : ℂ) =
      ∑ x ∈ s, ∑ y ∈ s, ((f x - f y) / (2 * Complex.I)) ^ k := by
  unfold differencePower
  split
  · rename_i he
    have hi : (2 * Complex.I) ^ k = (-4 : ℂ) ^ (k / 2) := by
      have h : (2 * Complex.I) ^ 2 = -4 := by rw [mul_pow, Complex.I_sq]; norm_num
      rw [← h, ← pow_mul, show 2 * (k / 2) = k by obtain ⟨m, rfl⟩ := he; omega]
    rw [Rat.cast_div, convolution s f p k hp, Rat.cast_pow, Rat.cast_neg, Rat.cast_ofNat]
    simp_rw [div_pow, hi, Finset.sum_div]
  · rename_i ho
    have hodd := (Nat.even_or_odd k).resolve_left ho
    let g := fun x y => ((f x - f y) / (2 * Complex.I)) ^ k
    have h : (∑ x ∈ s, ∑ y ∈ s, g x y) = -(∑ x ∈ s, ∑ y ∈ s, g x y) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [g]
      rw [← hodd.neg_pow, ← neg_div, neg_sub]
    rw [Rat.cast_zero]
    change 0 = ∑ x ∈ s, ∑ y ∈ s, g x y
    linear_combination (-1/2) * h

/-- Convert power sums to the monic product over ordered pairs. -/
theorem vietaList_differences (s : Finset ι) (f : ι → ℂ) (p : ℕ → ℚ) (n : ℕ)
    (hn : n = s.card ^ 2) (hp : ∀ j ≤ n, (p j : ℂ) = ∑ i ∈ s, f i ^ j) :
    (poly (vietaList (differencePower p) n)).map (algebraMap ℝ ℂ) =
      ∏ x ∈ s, ∏ y ∈ s, (X - C ((f x - f y) / (2 * Complex.I))) := by
  let g := fun u : ι × ι => (f u.1 - f u.2) / (2 * Complex.I)
  let t := s ×ˢ s
  have hc : n = Fintype.card ↥t := by rw [Fintype.card_coe, Finset.card_product, hn, sq]
  have hh (k : ℕ) (hk : k ≤ n) : (differencePower p k : ℂ) = ∑ u : t, g u ^ k := by
    rw [differencePower_spec s f p k (fun j hj => hp j (hj.trans hk)),
      Finset.univ_eq_attach]
    exact ((Finset.sum_attach t (fun u => g u ^ k)).trans
      (Finset.sum_product s s _)).symm
  rw [vietaList_spec (fun u : t => g u) _ _ hc hh, Finset.univ_eq_attach]
  exact (Finset.prod_attach t (fun u => X - C (g u))).trans (Finset.prod_product s s _)

end PlanarHgas.DenseRat
