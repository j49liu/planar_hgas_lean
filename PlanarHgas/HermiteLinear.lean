import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination

/-! Hermite reduction over a characteristic-zero field. Write D = G B with
B square-free and every factor of G dividing a power of B. The equation
for the primitive numerator P is linear modulo G. -/

namespace PlanarHgas.Hermite

open Polynomial

noncomputable section

variable {K : Type*} [Field K] {G B H P : K[X]}

-- Differentiation can remove at most one copy of each factor.
private theorem dvd_derivative_mul {n : ℕ} (h : G ∣ B ^ n) : G ∣ G.derivative * B := by
  induction n generalizing G with
  | zero =>
    rw [pow_zero] at h
    exact (isUnit_iff_dvd_one.mpr h).dvd
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨U, V, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    rw [derivative_mul, add_mul, mul_right_comm U.derivative, mul_assoc U V.derivative]
    exact dvd_add (mul_dvd_mul_right (ih hu) V)
      (mul_dvd_mul_left U (dvd_mul_of_dvd_right hv _))

-- If (P/G)' has only simple poles, reduce P/G to U/V. Then V² divides
-- B(U'V-UV'). Square-freeness forces V to divide U'V-UV', hence V'.
theorem no_simple_derivative [CharZero K] (hg : G ≠ 0) (hb : Squarefree B)
    (h : G * G ∣ (P.derivative * G - P * G.derivative) * B) : G ∣ P := by
  classical
  letI := EuclideanDomain.gcdMonoid K[X]
  let W := gcd P G
  let U := P / W
  let V := G / W
  have hw : W ≠ 0 := gcd_ne_zero_of_right hg
  have hp : P = W * U := (EuclideanDomain.mul_div_cancel' hw (gcd_dvd_left P G)).symm
  have hg' : G = W * V := (EuclideanDomain.mul_div_cancel' hw (gcd_dvd_right P G)).symm
  have hcop : IsCoprime U V := isCoprime_div_gcd_div_gcd hg
  have hv : V ≠ 0 := right_ne_zero_of_mul (hg' ▸ hg)
  have hred : V * V ∣ (U.derivative * V - U * V.derivative) * B := by
    apply (mul_dvd_mul_iff_left (mul_ne_zero hw hw)).mp
    rw [hp, hg', derivative_mul, derivative_mul] at h
    convert! h using 1 <;> ring
  have hd := hb.dvd_of_squarefree_of_mul_dvd_mul_left hred
  have hder : V ∣ V.derivative :=
    hcop.symm.dvd_of_dvd_mul_left ((dvd_sub_right (dvd_mul_left V U.derivative)).mp hd)
  have hunit : IsUnit V := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hv,
      natDegree_eq_zero_of_derivative_eq_zero (dvd_derivative_iff.mp hder), Nat.cast_zero]
  rw [hg', hp]
  exact mul_dvd_mul_left W hunit.dvd

-- H = G' B / G. The endomorphism sends P to G B (P/G)' modulo G.
private def operator (hg : G ≠ 0) (B H : K[X]) :
    degreeLT K G.natDegree →ₗ[K] degreeLT K G.natDegree where
  toFun p := ⟨(p.val.derivative * B - p.val * H) % G,
    mem_degreeLT.mpr (by rw [← degree_eq_natDegree hg]; exact degree_mod_lt _ hg)⟩
  map_add' p q := by
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, add_mul, add_sub_add_comm, Polynomial.add_mod]
  map_smul' a p := by
    apply Subtype.ext
    simp only [Submodule.coe_smul_of_tower, derivative_smul, smul_mul_assoc, ← smul_sub,
      Polynomial.mod_def, smul_modByMonic, RingHom.id_apply]

private theorem operator_injective [CharZero K] (hg : G ≠ 0) (hb : Squarefree B)
    (hh : G.derivative * B = G * H) : Function.Injective (operator hg B H) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have hd : G ∣ p.val.derivative * B - p.val * H :=
    EuclideanDomain.mod_eq_zero.mp (congrArg Subtype.val hp)
  have hdiv : G * G ∣ (p.val.derivative * G - p.val * G.derivative) * B := by
    rw [sub_mul, mul_assoc _ G.derivative, hh,
      show p.val.derivative * G * B - p.val * (G * H) =
        G * (p.val.derivative * B - p.val * H) by ring]
    exact mul_dvd_mul_left _ hd
  have hdeg : p.val.degree < G.degree := by
    rw [degree_eq_natDegree hg]
    exact mem_degreeLT.mp p.property
  exact Subtype.ext (eq_zero_of_dvd_of_degree_lt (no_simple_derivative hg hb hdiv) hdeg)

/-- The modular equation has a solution over the base field. Multiplying
through by G gives the polynomial identity for Hermite reduction. -/
theorem solve [CharZero K] (A : K[X]) (hg : G ≠ 0) (hb : Squarefree B)
    {n : ℕ} (hgB : G ∣ B ^ n) :
    ∃ P R : K[X], P.degree < G.degree ∧
      A * G = (P.derivative * G - P * G.derivative) * B + R * G ^ 2 := by
  obtain ⟨H, hh⟩ := dvd_derivative_mul hgB
  have surj := LinearMap.injective_iff_surjective.mp (operator_injective hg hb hh)
  have ha : A % G ∈ degreeLT K G.natDegree := by
    rw [mem_degreeLT, ← degree_eq_natDegree hg]
    exact degree_mod_lt A hg
  obtain ⟨p, hp⟩ := surj ⟨A % G, ha⟩
  have hd : G ∣ A - (p.val.derivative * B - p.val * H) := by
    rw [← EuclideanDomain.mod_eq_zero, Polynomial.sub_mod, sub_eq_zero]
    exact (congrArg Subtype.val hp).symm
  obtain ⟨R, hr⟩ := hd
  refine ⟨p.val, R, ?_, ?_⟩
  · rw [degree_eq_natDegree hg]
    exact mem_degreeLT.mp p.property
  · linear_combination G * hr + p.val * hh

end

end PlanarHgas.Hermite
