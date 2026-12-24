/-
Copyright 2026 Jun Liu. Licensed under Apache 2.0 (see CubicObstructionBasic.lean).
Adapted from HomogeneousObstruction/Basic.lean in
https://github.com/j49liu/homogeneous-lyapunov-counterexample-lean
at 0e39542d3ec6a49b287df47ebeb85d129cf8b55c.
The namespace and imports have been adapted for PlanarHgas.
-/
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PlanarHgas.CubicObstruction

open scoped BigOperators
open MvPolynomial

noncomputable section

abbrev Point := Fin 2 → ℝ
abbrev BivariatePolynomial := MvPolynomial (Fin 2) ℝ

/-- The first coordinate polynomial. -/
def X₀ : BivariatePolynomial := X 0

/-- The second coordinate polynomial. -/
def X₁ : BivariatePolynomial := X 1

/-- First component of the cubic vector field in (2.1) of the paper. -/
def field₁ : BivariatePolynomial :=
  4 * X₀ ^ 3 - X₀ ^ 2 * X₁ - 6 * X₀ * X₁ ^ 2 - X₁ ^ 3

/-- Second component of the cubic vector field in (2.2) of the paper. -/
def field₂ : BivariatePolynomial :=
  X₀ ^ 3 + 4 * X₀ ^ 2 * X₁ + X₀ * X₁ ^ 2 - 6 * X₁ ^ 3

/-- The explicit cubic vector field from the main theorem. -/
def vectorField : Fin 2 → BivariatePolynomial := ![field₁, field₂]

/-- Evaluation of a bivariate polynomial at a point of `ℝ²`. -/
def evalAt (P : BivariatePolynomial) (z : Point) : ℝ := eval z P

/-- Positive definiteness, including the required value at the origin. -/
def PositiveDefinite (P : BivariatePolynomial) : Prop :=
  evalAt P 0 = 0 ∧ ∀ z : Point, z ≠ 0 → 0 < evalAt P z

/-- A polynomial is homogeneous when it is homogeneous of some (initially unrestricted) degree. -/
def Homogeneous (P : BivariatePolynomial) : Prop :=
  ∃ n : ℕ, P.IsHomogeneous n

/-- Polynomial Lie derivative along the explicit cubic field, defined using `pderiv`. -/
def lieDerivative (P : BivariatePolynomial) : BivariatePolynomial :=
  ∑ i : Fin 2, pderiv i P * vectorField i

/-- The weak Lie-derivative inequality in main theorem item (3), at every point of `ℝ²`. -/
def LieNonpositive (P : BivariatePolynomial) : Prop :=
  ∀ z : Point, evalAt (lieDerivative P) z ≤ 0

/-- The punctured weak Lie-derivative inequality in the paper's definition of a
weak polynomial Lyapunov function. -/
def LieNonpositiveAwayFromZero (P : BivariatePolynomial) : Prop :=
  ∀ z : Point, z ≠ 0 → evalAt (lieDerivative P) z ≤ 0

@[simp] theorem evalAt_X₀ (z : Point) : evalAt X₀ z = z 0 := by
  simp [evalAt, X₀]

@[simp] theorem evalAt_X₁ (z : Point) : evalAt X₁ z = z 1 := by
  simp [evalAt, X₁]

@[simp] theorem evalAt_field₁ (z : Point) :
    evalAt field₁ z = 4 * z 0 ^ 3 - z 0 ^ 2 * z 1 - 6 * z 0 * z 1 ^ 2 - z 1 ^ 3 := by
  simp [evalAt, field₁, X₀, X₁]

@[simp] theorem evalAt_field₂ (z : Point) :
    evalAt field₂ z = z 0 ^ 3 + 4 * z 0 ^ 2 * z 1 + z 0 * z 1 ^ 2 - 6 * z 1 ^ 3 := by
  simp [evalAt, field₂, X₀, X₁]

/-- The radial polynomial identity used to derive the polar system in the
paper: `x f₁(x,y) + y f₂(x,y) = 4x⁴ - 2x²y² - 6y⁴`. -/
theorem radial_field_identity (z : Point) :
    z 0 * evalAt field₁ z + z 1 * evalAt field₂ z =
      4 * z 0 ^ 4 - 2 * z 0 ^ 2 * z 1 ^ 2 - 6 * z 1 ^ 4 := by
  rw [evalAt_field₁, evalAt_field₂]
  ring

/-- The angular polynomial identity used to derive the polar system in the
paper: `x f₂(x,y) - y f₁(x,y) = (x²+y²)²`. -/
theorem angular_field_identity (z : Point) :
    z 0 * evalAt field₂ z - z 1 * evalAt field₁ z =
      (z 0 ^ 2 + z 1 ^ 2) ^ 2 := by
  rw [evalAt_field₁, evalAt_field₂]
  ring

theorem field₁_isHomogeneous : field₁.IsHomogeneous 3 := by
  have hx : X₀.IsHomogeneous 1 := by simpa [X₀] using isHomogeneous_X ℝ (0 : Fin 2)
  have hy : X₁.IsHomogeneous 1 := by simpa [X₁] using isHomogeneous_X ℝ (1 : Fin 2)
  have h₁ : (4 * X₀ ^ 3).IsHomogeneous 3 := by
    simpa using (hx.pow 3).C_mul (4 : ℝ)
  have h₂ : (X₀ ^ 2 * X₁).IsHomogeneous 3 := by
    simpa using (hx.pow 2).mul hy
  have h₃ : (6 * X₀ * X₁ ^ 2).IsHomogeneous 3 := by
    simpa [mul_assoc] using (hx.mul (hy.pow 2)).C_mul (6 : ℝ)
  have h₄ : (X₁ ^ 3).IsHomogeneous 3 := by simpa using hy.pow 3
  exact ((h₁.sub h₂).sub h₃).sub h₄

theorem field₂_isHomogeneous : field₂.IsHomogeneous 3 := by
  have hx : X₀.IsHomogeneous 1 := by simpa [X₀] using isHomogeneous_X ℝ (0 : Fin 2)
  have hy : X₁.IsHomogeneous 1 := by simpa [X₁] using isHomogeneous_X ℝ (1 : Fin 2)
  have h₁ : (X₀ ^ 3).IsHomogeneous 3 := by simpa using hx.pow 3
  have h₂ : (4 * X₀ ^ 2 * X₁).IsHomogeneous 3 := by
    simpa [mul_assoc] using ((hx.pow 2).mul hy).C_mul (4 : ℝ)
  have h₃ : (X₀ * X₁ ^ 2).IsHomogeneous 3 := by
    simpa using hx.mul (hy.pow 2)
  have h₄ : (6 * X₁ ^ 3).IsHomogeneous 3 := by
    simpa using (hy.pow 3).C_mul (6 : ℝ)
  exact ((h₁.add h₂).add h₃).sub h₄

theorem vectorField_isHomogeneous (i : Fin 2) : (vectorField i).IsHomogeneous 3 := by
  fin_cases i <;> simp [vectorField, field₁_isHomogeneous, field₂_isHomogeneous]

/-- Analytic chain rule for a bivariate polynomial along a differentiable curve. -/
theorem eval_hasDerivAt (P : BivariatePolynomial)
    (γ : Fin 2 → ℝ → ℝ) (dγ : Fin 2 → ℝ) (t : ℝ)
    (hγ : ∀ i, HasDerivAt (γ i) (dγ i) t) :
    HasDerivAt (fun s => evalAt P (fun i => γ i s))
      (∑ i : Fin 2, evalAt (pderiv i P) (fun j => γ j t) * dγ i) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa [evalAt, MvPolynomial.pderiv_C] using hasDerivAt_const (x := t) (c := a)
  | add p q hp hq =>
      simpa [evalAt, map_add, add_mul, Finset.sum_add_distrib] using hp.add hq
  | mul_X p n hp =>
      have hh := hp.mul (hγ n)
      fin_cases n
      all_goals
        convert hh using 1
        · ext s
          simp [evalAt]
        · simp [evalAt, Finset.univ_fin2, add_mul]
          ring

/-- Standard parametrisation of the unit circle. -/
def circlePoint (θ : ℝ) : Point := ![Real.cos θ, Real.sin θ]

@[simp] theorem circlePoint_zero (θ : ℝ) : circlePoint θ 0 = Real.cos θ := by
  simp [circlePoint]

@[simp] theorem circlePoint_one (θ : ℝ) : circlePoint θ 1 = Real.sin θ := by
  simp [circlePoint]

/-- Derivative of `circlePoint`. -/
def circleTangent (θ : ℝ) : Point := ![-Real.sin θ, Real.cos θ]

/-- Restriction of a bivariate polynomial to the unit circle. -/
def circleTrace (P : BivariatePolynomial) (θ : ℝ) : ℝ :=
  evalAt P (circlePoint θ)

/-- Algebraic angular derivative of a circle trace. -/
def circleTraceDerivative (P : BivariatePolynomial) (θ : ℝ) : ℝ :=
  ∑ i : Fin 2, evalAt (pderiv i P) (circlePoint θ) * circleTangent θ i

/-- The radial coefficient `-1 + 5 cos(2θ)` in the polar form of the field. -/
def radialCoefficient (θ : ℝ) : ℝ := -1 + 5 * Real.cos (2 * θ)

theorem circleTrace_hasDerivAt (P : BivariatePolynomial) (θ : ℝ) :
    HasDerivAt (circleTrace P) (circleTraceDerivative P θ) θ := by
  apply eval_hasDerivAt P (fun i t => circlePoint t i) (circleTangent θ) θ
  intro i
  fin_cases i
  · simpa [circlePoint, circleTangent] using Real.hasDerivAt_cos θ
  · simpa [circlePoint, circleTangent] using Real.hasDerivAt_sin θ

theorem circleTrace_differentiable (P : BivariatePolynomial) : Differentiable ℝ (circleTrace P) :=
  fun θ => (circleTrace_hasDerivAt P θ).differentiableAt

theorem circlePoint_ne_zero (θ : ℝ) : circlePoint θ ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp only [circlePoint_zero, Pi.zero_apply] at h₀
  simp only [circlePoint_one, Pi.zero_apply] at h₁
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem PositiveDefinite.circleTrace_pos {P : BivariatePolynomial}
    (hP : PositiveDefinite P) (θ : ℝ) : 0 < circleTrace P θ :=
  hP.2 (circlePoint θ) (circlePoint_ne_zero θ)

theorem circlePoint_periodic : Function.Periodic circlePoint (2 * Real.pi) := by
  intro θ
  funext i
  fin_cases i
  · exact Real.cos_add_two_pi θ
  · exact Real.sin_add_two_pi θ

theorem circleTrace_periodic (P : BivariatePolynomial) :
    Function.Periodic (circleTrace P) (2 * Real.pi) := by
  intro θ
  simp only [circleTrace, circlePoint_periodic θ]

theorem circleTrace_continuous (P : BivariatePolynomial) : Continuous (circleTrace P) :=
  (circleTrace_differentiable P).continuous

theorem circleTraceDerivative_eq (P : BivariatePolynomial) (θ : ℝ) :
    circleTraceDerivative P θ =
      -Real.sin θ * circleTrace (pderiv 0 P) θ +
        Real.cos θ * circleTrace (pderiv 1 P) θ := by
  simp [circleTraceDerivative, Fin.sum_univ_two, circleTangent, circleTrace]
  ring

theorem circleTraceDerivative_continuous (P : BivariatePolynomial) :
    Continuous (circleTraceDerivative P) := by
  rw [show circleTraceDerivative P = fun θ =>
      -Real.sin θ * circleTrace (pderiv 0 P) θ +
        Real.cos θ * circleTrace (pderiv 1 P) θ by
    funext θ
    exact circleTraceDerivative_eq P θ]
  exact (Real.continuous_sin.neg.mul (circleTrace_continuous _)).add
    (Real.continuous_cos.mul (circleTrace_continuous _))

theorem circleTraceDerivative_periodic (P : BivariatePolynomial) :
    Function.Periodic (circleTraceDerivative P) (2 * Real.pi) := by
  intro θ
  rw [circleTraceDerivative_eq, circleTraceDerivative_eq]
  rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
  rw [circleTrace_periodic (pderiv 0 P) θ, circleTrace_periodic (pderiv 1 P) θ]

/-- Euler's identity evaluated at a point. -/
theorem euler_eval {P : BivariatePolynomial} {n : ℕ} (hP : P.IsHomogeneous n) (z : Point) :
    ∑ i : Fin 2, z i * evalAt (pderiv i P) z = n * evalAt P z := by
  have h := congrArg (eval z) hP.sum_X_mul_pderiv
  simpa [evalAt, map_sum, nsmul_eq_mul] using h

/-- The manuscript's radial Cartesian identity restricted to the unit
circle: `cos θ f₁ + sin θ f₂ = -1 + 5 cos(2θ)`. -/
theorem radial_field_on_circle (θ : ℝ) :
    Real.cos θ * evalAt field₁ (circlePoint θ) +
        Real.sin θ * evalAt field₂ (circlePoint θ) =
      radialCoefficient θ := by
  have hrad := radial_field_identity (circlePoint θ)
  simp only [circlePoint_zero, circlePoint_one] at hrad
  rw [hrad]
  simp only [radialCoefficient, Real.cos_two_mul]
  have hunit : Real.cos θ ^ 2 + Real.sin θ ^ 2 - 1 = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  calc
    4 * Real.cos θ ^ 4 - 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 -
          6 * Real.sin θ ^ 4 =
        -1 + 5 * (2 * Real.cos θ ^ 2 - 1) +
          (Real.cos θ ^ 2 + Real.sin θ ^ 2 - 1) *
            (4 * Real.cos θ ^ 2 - 6 * Real.sin θ ^ 2 - 6) := by ring
    _ = -1 + 5 * (2 * Real.cos θ ^ 2 - 1) := by rw [hunit, zero_mul, add_zero]

/-- The manuscript's angular Cartesian identity restricted to the unit
circle: `cos θ f₂ - sin θ f₁ = 1`. -/
theorem angular_field_on_circle (θ : ℝ) :
    Real.cos θ * evalAt field₂ (circlePoint θ) -
        Real.sin θ * evalAt field₁ (circlePoint θ) = 1 := by
  have hang := angular_field_identity (circlePoint θ)
  simp only [circlePoint_zero, circlePoint_one] at hang
  rw [hang]
  have hunit : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hunit, one_pow]

/-- Solving the manuscript's radial and angular identities for the first
unit-circle field component. -/
theorem field₁_on_circle (θ : ℝ) :
    evalAt field₁ (circlePoint θ) =
      radialCoefficient θ * Real.cos θ - Real.sin θ := by
  have hrad := radial_field_on_circle θ
  have hang := angular_field_on_circle θ
  have hunit : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  calc
    evalAt field₁ (circlePoint θ) =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
          evalAt field₁ (circlePoint θ) := by rw [hunit, one_mul]
    _ = Real.cos θ *
          (Real.cos θ * evalAt field₁ (circlePoint θ) +
            Real.sin θ * evalAt field₂ (circlePoint θ)) -
        Real.sin θ *
          (Real.cos θ * evalAt field₂ (circlePoint θ) -
            Real.sin θ * evalAt field₁ (circlePoint θ)) := by ring
    _ = radialCoefficient θ * Real.cos θ - Real.sin θ := by
      rw [hrad, hang]
      ring

/-- Solving the manuscript's radial and angular identities for the second
unit-circle field component. -/
theorem field₂_on_circle (θ : ℝ) :
    evalAt field₂ (circlePoint θ) =
      radialCoefficient θ * Real.sin θ + Real.cos θ := by
  have hrad := radial_field_on_circle θ
  have hang := angular_field_on_circle θ
  have hunit : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  calc
    evalAt field₂ (circlePoint θ) =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
          evalAt field₂ (circlePoint θ) := by rw [hunit, one_mul]
    _ = Real.sin θ *
          (Real.cos θ * evalAt field₁ (circlePoint θ) +
            Real.sin θ * evalAt field₂ (circlePoint θ)) +
        Real.cos θ *
          (Real.cos θ * evalAt field₂ (circlePoint θ) -
            Real.sin θ * evalAt field₁ (circlePoint θ)) := by ring
    _ = radialCoefficient θ * Real.sin θ + Real.cos θ := by
      rw [hrad, hang]
      ring

theorem evalAt_lieDerivative (P : BivariatePolynomial) (z : Point) :
    evalAt (lieDerivative P) z =
      evalAt (pderiv 0 P) z * evalAt field₁ z +
      evalAt (pderiv 1 P) z * evalAt field₂ z := by
  simp [lieDerivative, evalAt, vectorField, Finset.univ_fin2]

@[simp] theorem evalAt_lieDerivative_zero (P : BivariatePolynomial) :
    evalAt (lieDerivative P) 0 = 0 := by
  rw [evalAt_lieDerivative]
  simp

/-- For this vector field, whose value at the origin is zero, the paper's
punctured Lie inequality is equivalent to the all-point formulation. -/
theorem lieNonpositive_iff_awayFromZero (P : BivariatePolynomial) :
    LieNonpositive P ↔ LieNonpositiveAwayFromZero P := by
  constructor
  · intro h z _hz
    exact h z
  · intro h z
    by_cases hz : z = 0
    · subst z
      simp
    · exact h z hz

/-- The Lie derivative of a positive-degree homogeneous polynomial along the
cubic field is homogeneous of degree two higher. -/
theorem lieDerivative_isHomogeneous {P : BivariatePolynomial} {n : ℕ}
    (hn : 0 < n) (hP : P.IsHomogeneous n) :
    (lieDerivative P).IsHomogeneous (n + 2) := by
  rw [lieDerivative]
  apply IsHomogeneous.sum Finset.univ (fun i : Fin 2 ↦ pderiv i P * vectorField i) (n + 2)
  intro i _hi
  have hi := (hP.pderiv (i := i)).mul (vectorField_isHomogeneous i)
  convert hi using 1
  omega

/-- Polar identity (4.2) at radius one, obtained from the chain rule and Euler's identity. -/
theorem lieDerivative_on_circle {P : BivariatePolynomial} {n : ℕ}
    (hP : P.IsHomogeneous n) (θ : ℝ) :
    evalAt (lieDerivative P) (circlePoint θ) =
      circleTraceDerivative P θ + n * radialCoefficient θ * circleTrace P θ := by
  rw [evalAt_lieDerivative, field₁_on_circle, field₂_on_circle]
  have he := euler_eval hP (circlePoint θ)
  simp only [Fin.sum_univ_two, circlePoint_zero, circlePoint_one] at he
  simp only [circleTraceDerivative, Fin.sum_univ_two, circleTangent, Matrix.cons_val_zero,
    Matrix.cons_val_one, circleTrace]
  calc
    evalAt ((pderiv 0) P) (circlePoint θ) *
          (radialCoefficient θ * Real.cos θ - Real.sin θ) +
        evalAt ((pderiv 1) P) (circlePoint θ) *
          (radialCoefficient θ * Real.sin θ + Real.cos θ) =
      evalAt ((pderiv 0) P) (circlePoint θ) * (-Real.sin θ) +
        evalAt ((pderiv 1) P) (circlePoint θ) * Real.cos θ +
        radialCoefficient θ *
          (Real.cos θ * evalAt ((pderiv 0) P) (circlePoint θ) +
           Real.sin θ * evalAt ((pderiv 1) P) (circlePoint θ)) := by ring
    _ = evalAt ((pderiv 0) P) (circlePoint θ) * (-Real.sin θ) +
          evalAt ((pderiv 1) P) (circlePoint θ) * Real.cos θ +
          n * radialCoefficient θ * evalAt P (circlePoint θ) := by
      rw [he]
      ring

end

end PlanarHgas.CubicObstruction

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
