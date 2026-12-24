import PlanarHgas.FactorHeightSquarefree

/-! Heights of the monic gcd and its complementary factor in Hermite reduction. -/

namespace PlanarHgas.FactorHeight

open Polynomial

variable {P : ℤ[X]} {f : ℚ[X]} {τ : ℕ}

/-- Both parts of every reduced coefficient have at most b bits in the paper's convention. -/
def RationalBits (f : ℚ[X]) (b : ℕ) : Prop :=
  ∀ i, |(f.coeff i).num| ≤ (2 : ℤ) ^ b ∧ ((f.coeff i).den : ℤ) ≤ (2 : ℤ) ^ b

private theorem reduce_fraction {a d : ℤ} (hd : d ≠ 0) :
    |((a : ℚ) / d).num| ≤ |a| ∧ (((a : ℚ) / d).den : ℤ) ≤ |d| := by
  obtain ⟨c, ha, hc⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den a hd
  have h : 1 ≤ |c| := Int.one_le_abs (left_ne_zero_of_mul (hc ▸ hd))
  constructor
  · calc
      _ ≤ |c| * |((a : ℚ) / d).num| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |a| := by rw [← abs_mul, ← ha]
  · calc
      _ ≤ |c| * (((a : ℚ) / d).den : ℤ) := le_mul_of_one_le_left (by positivity) h
      _ = |d| := by rw [← Int.abs_natCast, ← abs_mul, ← hc]

/-- The integral primitive associate of a monic rational polynomial is obtained
by multiplying it by the leading coefficient of that associate. -/
theorem primitive_of_monic (hf : f.Monic) :
    ∃ G : ℤ[X], G.IsPrimitive ∧ G.map (algebraMap ℤ ℚ) = f * C (G.leadingCoeff : ℚ) := by
  obtain ⟨G, hg, hu⟩ := primitive_associate hf.ne_zero
  obtain ⟨u, he⟩ := hu.symm
  obtain ⟨c, _, hu'⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hu'] at he
  have hc := congrArg leadingCoeff he
  rw [leadingCoeff_mul, hf.leadingCoeff, one_mul, leadingCoeff_C,
    leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)] at hc
  rw [hc] at he
  exact ⟨G, hg, he.symm⟩

/-- Even when the quotient is only known to divide the input over ℚ, a monic
cofactor makes its measure at most that of the input. -/
private theorem quotient_bits {B : ℤ[X]} (hp : P ≠ 0) (hf : f.Monic)
    (he : P.map (algebraMap ℤ ℚ) = f * B.map (algebraMap ℤ ℚ))
    (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ τ) :
    ∀ i, |B.coeff i| ≤ (2 : ℤ) ^ (τ + 2 * P.natDegree) := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  have he' := congrArg (Polynomial.map (algebraMap ℚ ℂ)) he
  rw [Polynomial.map_mul, map_map, map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ] at he'
  have hd : B.map (algebraMap ℤ ℂ) ∣ P.map (algebraMap ℤ ℂ) := by
    rw [he']
    exact dvd_mul_left _ _
  have hdeg := natDegree_le_of_dvd hd ((Polynomial.map_ne_zero_iff hi).mpr hp)
  rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi] at hdeg
  apply bits_of_mahler hdeg _ hc
  rw [he', mahlerMeasure_mul]
  apply le_mul_of_one_le_left (mahlerMeasure_nonneg _)
  apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
  rw [(hf.map _).leadingCoeff, norm_one]

/-- For a monic divisor, the reduced numerators and denominators are small,
and the complementary factor has integer coefficients of the same size bound. -/
theorem monic_divisor_bits (hp : P ≠ 0) (hf : f.Monic)
    (hd : f ∣ P.map (algebraMap ℤ ℚ)) (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ τ) :
    RationalBits f (τ + 2 * P.natDegree) ∧
    ∃ B : ℤ[X], P.map (algebraMap ℤ ℚ) / f = B.map (algebraMap ℤ ℚ) ∧
      ∀ i, |B.coeff i| ≤ (2 : ℤ) ^ (τ + 2 * P.natDegree) := by
  obtain ⟨G, hg, he⟩ := primitive_of_monic hf
  have hl := leadingCoeff_ne_zero.mpr hg.ne_zero
  have hu : IsUnit (C (G.leadingCoeff : ℚ)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hl))
  have hdiv : G ∣ P := primitive_dvd hg (by rw [he, hu.mul_right_dvd]; exact hd)
  constructor
  · intro i
    have hi : f.coeff i = (G.coeff i : ℚ) / G.leadingCoeff := by
      apply (eq_div_iff (Int.cast_ne_zero.mpr hl)).mpr
      rw [mul_comm] at he
      rw [mul_comm, ← coeff_C_mul, ← he, coeff_map]
      rfl
    rw [hi]
    obtain ⟨hn, hden⟩ := reduce_fraction (a := G.coeff i) hl
    exact ⟨hn.trans (factor_bits hp hdiv hc i),
      hden.trans (factor_bits hp hdiv hc G.natDegree)⟩
  · obtain ⟨H, hH⟩ := hdiv
    let B := C G.leadingCoeff * H
    have hfac : P.map (algebraMap ℤ ℚ) = f * B.map (algebraMap ℤ ℚ) := by
      rw [hH, Polynomial.map_mul, he, mul_assoc]
      unfold B
      rw [Polynomial.map_mul, map_C]
      rfl
    exact ⟨B, by rw [hfac, mul_div_cancel_left₀ _ hf.ne_zero], quotient_bits hp hf hfac hc⟩

/-- Applied to D and D', this bounds the two factors used in Hermite reduction. -/
theorem hermite_factor_bits (hp : P ≠ 0) (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ τ) :
    let D := P.map (algebraMap ℤ ℚ)
    let G := gcd D D.derivative
    RationalBits G (τ + 2 * P.natDegree) ∧
    ∃ B : ℤ[X], D / G = B.map (algebraMap ℤ ℚ) ∧
      ∀ i, |B.coeff i| ≤ (2 : ℤ) ^ (τ + 2 * P.natDegree) := by
  let D := P.map (algebraMap ℤ ℚ)
  have hd : D ≠ 0 := (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr hp
  have hm : (gcd D D.derivative).Monic := by
    rw [← normalize_gcd]
    exact monic_normalize (gcd_ne_zero_of_left hd)
  exact monic_divisor_bits hp hm (gcd_dvd_left _ _) hc

/-- The quotient by the derivative gcd divides exactly those polynomials
that vanish on all the roots. -/
theorem gcd_quotient_dvd_iff {D : ℚ[X]} (h : D ≠ 0) (B : ℚ[X]) :
    D / gcd D D.derivative ∣ B ↔
      ∀ z : ℂ, (D.map (algebraMap ℚ ℂ)).IsRoot z → (B.map (algebraMap ℚ ℂ)).IsRoot z := by
  rw [isRoot_of_isRoot_iff_dvd_derivative_mul (Polynomial.map_ne_zero h), derivative_map,
    ← Polynomial.map_mul, map_dvd_map']
  let G := gcd D D.derivative
  have hg : G ≠ 0 := gcd_ne_zero_of_left h
  have hc := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero (p := D) (q := D.derivative) hg
  have he : D ∣ D.derivative * B ↔ D / G ∣ (D.derivative / G) * B := by
    symm
    rw [← mul_dvd_mul_iff_left hg, ← mul_assoc,
      EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _),
      EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)]
  rw [he]
  exact ⟨fun hh => dvd_mul_of_dvd_right hh _, hc.dvd_of_dvd_mul_left⟩

theorem gcd_quotient_separable {D : ℚ[X]} (h : D ≠ 0) :
    (D / gcd D D.derivative).Separable := by
  obtain ⟨B, k, hb, _, hpow⟩ := exists_squarefree_dvd_pow_of_ne_zero h
  apply (PerfectField.separable_iff_squarefree.mpr hb).of_dvd
  rw [gcd_quotient_dvd_iff h]
  intro z hz
  have he := eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd (algebraMap ℚ ℂ) hpow) hz
  rw [Polynomial.map_pow, eval_pow] at he
  exact by_contra fun hn => pow_ne_zero k hn he

/-- The actual Hermite denominator D / gcd(D,D') is integral, separable and has
exactly the roots of D. The gcd and the quotient both obey the same linear bit bound. -/
theorem hermite_denominator (hp : P ≠ 0) (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ τ) :
    let D := P.map (algebraMap ℤ ℚ)
    let G := gcd D D.derivative
    RationalBits G (τ + 2 * P.natDegree) ∧
    ∃ B : ℤ[X], D / G = B.map (algebraMap ℤ ℚ) ∧
      (B.map (algebraMap ℤ ℂ)).Separable ∧
      (∀ z : ℂ, (B.map (algebraMap ℤ ℂ)).eval z = 0 ↔ (P.map (algebraMap ℤ ℂ)).eval z = 0) ∧
      ∀ i, |B.coeff i| ≤ (2 : ℤ) ^ (τ + 2 * P.natDegree) := by
  obtain ⟨hg, B, he, hb⟩ := hermite_factor_bits hp hc
  let D := P.map (algebraMap ℤ ℚ)
  let G := gcd D D.derivative
  have hd : D ≠ 0 := (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr hp
  have hdvd : B.map (algebraMap ℤ ℚ) ∣ D :=
    ⟨G, by rw [mul_comm, ← he]; exact (EuclideanDomain.mul_div_cancel'
      (gcd_ne_zero_of_left hd) (gcd_dvd_left D D.derivative)).symm⟩
  refine ⟨hg, B, he, ?_, ?_, hb⟩
  · have hs := gcd_quotient_separable hd
    rw [he] at hs
    have hm := hs.map (f := algebraMap ℚ ℂ)
    rwa [map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ] at hm
  · have hcov := (gcd_quotient_dvd_iff hd _).mp (dvd_of_eq he)
    have hh := Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd
    unfold D at hcov hh
    simp only [map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ] at hcov hh
    exact fun z => ⟨eval_eq_zero_of_dvd_of_eval_eq_zero hh, hcov z⟩

end PlanarHgas.FactorHeight
