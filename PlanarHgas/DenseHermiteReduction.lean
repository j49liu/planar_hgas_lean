import PlanarHgas.DenseHermiteLinear
import PlanarHgas.DenseDiv
import PlanarHgas.HermiteReduction

/-!
# Executable Hermite reduction for dense rational polynomials

Write `D = G B` with `G = gcd D D'`. We find the numerator `P` of the primitive
by solving the linear congruence `(P' G - P G') B = A G` modulo `G²`.
The quotient of the difference by `G²` is the numerator of the remaining
fraction with square-free denominator `B`.
-/

namespace PlanarHgas.DenseRat

open Polynomial

/-- Over the complex numbers every root of the input occurs in the square-free part.
Raising the latter to the total number of roots suffices for divisibility. -/
theorem squarefreePart_cover {d : List ℚ} (hd : poly d ≠ 0) :
    ∃ n : ℕ, poly d ∣ poly (squarefreePart d) ^ n := by
  let f := algebraMap ℝ ℂ
  refine ⟨((poly d).map f).roots.card, (map_dvd_map' f).mp ?_⟩
  rw [Polynomial.map_pow]
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (Polynomial.map_ne_zero hd)
  rw [roots_pow, Multiset.le_iff_count]
  intro x
  have hle := Multiset.count_le_card x ((poly d).map f).roots
  rw [count_roots] at hle
  rw [Multiset.count_nsmul, count_roots, count_roots, rootMultiplicity_squarefreePart_map]
  by_cases h : ((poly d).map f).rootMultiplicity x = 0
  · simp [h]
  · rw [min_eq_left (Nat.one_le_iff_ne_zero.mpr h), mul_one]
    exact hle

private def cleared (g b p : List ℚ) : List ℚ :=
  mul (sub (mul (deriv p) g) (mul p (deriv g))) b

private theorem poly_cleared (g b p : List ℚ) :
    poly (cleared g b p) =
      ((poly p).derivative * poly g - poly p * (poly g).derivative) * poly b := by
  simp only [cleared, poly_mul, poly_sub, poly_deriv]

private noncomputable def modOperator (G B : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := ((P.derivative * G - P * G.derivative) * B) % (G ^ 2)
  map_add' P Q := by
    simp only [map_add, add_mul, add_sub_add_comm, Polynomial.add_mod]
  map_smul' t P := by
    simp only [derivative_smul, smul_mul_assoc, ← smul_sub, Polynomial.mod_def,
      smul_modByMonic, RingHom.id_apply]

private def modColumn (g b p : List ℚ) : List ℚ := rem (cleared g b p) (mul g g)

private theorem poly_modColumn (g b p : List ℚ) :
    poly (modColumn g b p) = modOperator (poly g) (poly b) (poly p) := by
  rw [modColumn, poly_rem, poly_cleared, poly_mul, ← sq]
  rfl

/-- Numerator of the proper rational primitive with denominator `G`. -/
def primitiveNum (a g b : List ℚ) : List ℚ :=
  linearSolve (deg g) (modColumn g b) (rem (mul a g) (mul g g))

/-- Reduced numerator when the denominator is split as `G B`. -/
def reducedNum (a g b : List ℚ) : List ℚ :=
  if lc a = 0 then []
  else quot (sub (mul a g) (cleared g b (primitiveNum a g b))) (mul g g)

private theorem primitive_spec (a g b : List ℚ) (hg : poly g ≠ 0) (hb : Squarefree (poly b))
    {n : ℕ} (hgb : poly g ∣ poly b ^ n) :
    (poly (primitiveNum a g b)).degree < (poly g).degree ∧
      poly g ^ 2 ∣ poly a * poly g - poly (cleared g b (primitiveNum a g b)) := by
  let y := rem (mul a g) (mul g g)
  have hy : poly y = (poly a * poly g) % (poly g ^ 2) := by
    rw [show y = rem (mul a g) (mul g g) from rfl, poly_rem, poly_mul, poly_mul, sq]
  have hex : ∃ P ∈ degreeLT ℝ (deg g), modOperator (poly g) (poly b) P = poly y := by
    obtain ⟨P, R, hp, he⟩ := Hermite.solve (poly a) hg hb hgb
    refine ⟨P, ?_, ?_⟩
    · rw [mem_degreeLT, deg_eq, ← degree_eq_natDegree hg]
      exact hp
    · rw [hy]
      symm
      apply Polynomial.mod_eq_of_dvd_sub
      rw [he, add_sub_cancel_left]
      exact dvd_mul_left _ _
  obtain ⟨hp, he⟩ := linearSolve_spec (deg g) (modColumn g b) y
    (modOperator (poly g) (poly b)) (poly_modColumn g b) hex
  change poly (primitiveNum a g b) ∈ degreeLT ℝ (deg g) at hp
  rw [mem_degreeLT, deg_eq, ← degree_eq_natDegree hg] at hp
  rw [hy] at he
  refine ⟨hp, ?_⟩
  rw [← EuclideanDomain.mod_eq_zero, Polynomial.sub_mod, sub_eq_zero, poly_cleared]
  exact he.symm

theorem reducedNum_identity (a g b : List ℚ) (ha : poly a ≠ 0) (hg : poly g ≠ 0)
    (hb : Squarefree (poly b)) {n : ℕ} (hgb : poly g ∣ poly b ^ n) :
    let P := poly (primitiveNum a g b)
    P.degree < (poly g).degree ∧
      poly a * poly g = (P.derivative * poly g - P * (poly g).derivative) * poly b +
        poly (reducedNum a g b) * poly g ^ 2 := by
  obtain ⟨hp, hdiv⟩ := primitive_spec a g b hg hb hgb
  refine ⟨hp, ?_⟩
  rw [reducedNum, if_neg ((lc_ne_zero_iff a).mpr ha), poly_quot, poly_sub, poly_mul, poly_mul,
    ← sq, mul_comm (_ / _), EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hg) hdiv,
    poly_cleared, add_sub_cancel]

-- In the identity, the numerator of the derivative of a proper fraction
-- has degree at most 2 deg G − 2. This preserves the degree gap of two.
private theorem reduced_gap {A G B P R : ℝ[X]} (hg : G ≠ 0) (hp : P.degree < G.degree)
    (hgap : A.natDegree + 2 ≤ G.natDegree + B.natDegree)
    (hid : A * G = (P.derivative * G - P * G.derivative) * B + R * G ^ 2) :
    R = 0 ∨ R.natDegree + 2 ≤ B.natDegree := by
  refine or_iff_not_imp_left.mpr fun hr => ?_
  have hder : ((P.derivative * G - P * G.derivative) * B).natDegree + 2 ≤
      2 * G.natDegree + B.natDegree := by
    by_cases hp0 : P = 0
    · simp only [hp0, map_zero, zero_mul, sub_zero, natDegree_zero]
      omega
    have hlt := natDegree_lt_natDegree hp0 hp
    have hright : (P * G.derivative).natDegree ≤ P.natDegree + G.derivative.natDegree :=
      natDegree_mul_le
    have hdg := natDegree_derivative_le G
    have hleft : (P.derivative * G).natDegree + 2 ≤ 2 * G.natDegree := by
      by_cases hc : P.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero hc, derivative_C, zero_mul, natDegree_zero]
        omega
      have hdp := natDegree_derivative_lt hc
      exact (Nat.add_le_add_right natDegree_mul_le 2).trans (by omega)
    have hsub := natDegree_sub_le (P.derivative * G) (P * G.derivative)
    exact (Nat.add_le_add_right natDegree_mul_le 2).trans (by omega)
  have hA : (A * G).natDegree ≤ A.natDegree + G.natDegree := natDegree_mul_le
  have h := natDegree_sub_le (A * G) ((P.derivative * G - P * G.derivative) * B)
  rw [show A * G - (P.derivative * G - P * G.derivative) * B = R * G ^ 2 by
    rw [hid, add_sub_cancel_left], natDegree_mul hr (pow_ne_zero _ hg), natDegree_pow] at h
  omega

/-- The executable numerator satisfies the algebraic Hermite reduction identity,
including the degree bounds needed for integration. -/
theorem reducedNum_spec (a d g b : List ℚ) (hd : poly d ≠ 0)
    (hgap : poly a = 0 ∨ (poly a).natDegree + 2 ≤ (poly d).natDegree)
    (hfac : poly d = poly g * poly b) (hb : b = squarefreePart d) :
    ∃ P, Hermite.Reduction (poly a) (poly d) (poly g) (poly b) P (poly (reducedNum a g b)) := by
  subst b
  have hg := left_ne_zero_of_mul (hfac ▸ hd : poly g * poly (squarefreePart d) ≠ 0)
  have hs := separable_squarefreePart hd
  have hcover := squarefreePart_cover hd
  by_cases ha : poly a = 0
  · have hr : poly (reducedNum a g (squarefreePart d)) = 0 := by
      rw [reducedNum, if_pos ((lc_eq_zero_iff a).mpr ha), poly_nil]
    rw [hr, ha]
    refine ⟨0, hfac, hcover, hs, ?_, ?_, by simp, fun _ => Or.inl rfl⟩
    · simp [degree_eq_natDegree hg]
    · simp [degree_eq_natDegree hs.ne_zero]
  · have hgap := hgap.resolve_left ha
    obtain ⟨n, hn⟩ := hcover
    have hgb : poly g ∣ poly (squarefreePart d) ^ n :=
      (show poly g ∣ poly d by rw [hfac]; exact dvd_mul_right _ _).trans hn
    obtain ⟨hp, hid⟩ := reducedNum_identity a g _ ha hg hs.squarefree hgb
    rw [hfac, natDegree_mul hg hs.ne_zero] at hgap
    have hr := reduced_gap hg hp hgap hid
    refine ⟨_, hfac, ⟨n, hn⟩, hs, hp, ?_, hid, fun _ => hr⟩
    rcases hr with hr | hr
    · simp [hr, degree_eq_natDegree hs.ne_zero]
    · exact degree_lt_degree (by omega)

end PlanarHgas.DenseRat
