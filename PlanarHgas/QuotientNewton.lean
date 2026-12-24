import PlanarHgas.Newton
import PlanarHgas.QuotientAlgebra
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Newton iteration in a polynomial quotient, Lemma 6.4(ii). Working over
a coefficient field K inside ℂ also verifies that the inverses stay over K. -/

namespace PlanarHgas.Newton

open Polynomial

noncomputable section

variable {K : Type*} [Field K] {D : K[X]}

/-- The Newton recurrence in K[X]/(D). The parameter i represents √(-1).
The unit theorem below ensures that every ring inverse is genuine. -/
def quotientIterate (D : K[X]) (i : K) : ℕ → AdjoinRoot D
  | 0 => AdjoinRoot.of D (-i) * AdjoinRoot.root D
  | k + 1 =>
    let x := quotientIterate D i k
    (x + Ring.inverse x) * AdjoinRoot.of D (2 : K)⁻¹

section BaseField

variable [Algebra K ℂ] {i : K}

-- Bézout over K suffices even if D does not split in K.
private theorem unit_of_nonvanishing {x : AdjoinRoot D}
    (h : ∀ (z : ℂ) (hz : D.eval₂ (algebraMap K ℂ) z = 0),
      AdjoinRoot.lift (algebraMap K ℂ) z hz x ≠ 0) : IsUnit x := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have hcop : IsCoprime p D := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K ℂ]
    intro z
    by_cases hz : aeval z D = 0
    · left
      simpa only [aeval_def, AdjoinRoot.lift_mk] using h z hz
    · exact Or.inr hz
  obtain ⟨a, b, hab⟩ := hcop
  apply IsUnit.of_mul_eq_one (AdjoinRoot.mk D a)
  rw [mul_comm]
  simpa only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one]
    using congrArg (AdjoinRoot.mk D) hab

/-- Every iterate is a unit and its value at every complex root is the scalar
Newton iterate. This also holds before extending coefficients from K to ℂ. -/
theorem quotientIterate_spec (hi : algebraMap K ℂ i = Complex.I)
    (hne : ∀ z : ℂ, D.eval₂ (algebraMap K ℂ) z = 0 → z.im ≠ 0) (k : ℕ) :
    IsUnit (quotientIterate D i k) ∧
      ∀ (z : ℂ) (hz : D.eval₂ (algebraMap K ℂ) z = 0),
        AdjoinRoot.lift (algebraMap K ℂ) z hz (quotientIterate D i k) =
          iterate (-Complex.I * z) k := by
  have unit (k : ℕ) (he : ∀ (z : ℂ) (hz : D.eval₂ (algebraMap K ℂ) z = 0),
      AdjoinRoot.lift (algebraMap K ℂ) z hz (quotientIterate D i k) =
        iterate (-Complex.I * z) k) : IsUnit (quotientIterate D i k) := by
    apply unit_of_nonvanishing
    intro z hz
    rw [he z hz]
    exact iterate_ne_zero (by simpa [neg_mul, Complex.I_mul_re] using hne z hz) k
  induction k with
  | zero =>
    refine (fun he => And.intro (unit 0 he) he) ?_
    intro z hz
    rw [quotientIterate, map_mul, AdjoinRoot.lift_of, AdjoinRoot.lift_root, map_neg, hi,
      iterate]
  | succ k ih =>
    refine (fun he => And.intro (unit (k+1) he) he) ?_
    intro z hz
    let ev := AdjoinRoot.lift (algebraMap K ℂ) z hz
    have hinv : ev (Ring.inverse (quotientIterate D i k)) = (ev (quotientIterate D i k))⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← map_mul, Ring.mul_inverse_cancel _ ih.1, map_one]
    simp only [quotientIterate, map_mul, map_add, AdjoinRoot.lift_of, map_inv₀, map_ofNat,
      show AdjoinRoot.lift _ z hz (Ring.inverse (quotientIterate D i k)) = _ from hinv,
      ev, ih.2 z hz, iterate, div_eq_mul_inv]

end BaseField

/-- In the complex quotient, the evaluation vector is coordinatewise Newton iteration. -/
theorem quotientIterate_complex {D : ℂ[X]}
    (hne : ∀ z : ℂ, D.eval z = 0 → z.im ≠ 0) (k : ℕ) :
    IsUnit (quotientIterate D Complex.I k) ∧
      ∀ z : ↥D.roots.toFinset, rootEvaluation D (quotientIterate D Complex.I k) z =
        iterate (-Complex.I * z.val) k := by
  have h (z : ℂ) (hz : D.eval₂ (algebraMap ℂ ℂ) z = 0) : z.im ≠ 0 :=
    hne z (eval₂_id.symm.trans hz)
  obtain ⟨hu, he⟩ := quotientIterate_spec (i := Complex.I) rfl h k
  refine ⟨hu, fun z => ?_⟩
  have hz : D.eval z.val = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp z.property)
  exact he z.val (eval₂_id.trans hz)

/-- Evaluating the quotient expression for Sₖ gives the weighted sum used
in the convergence estimate. -/
theorem ellClass_newton {D : ℂ[X]} (A : ℂ[X])
    (hne : ∀ z : ℂ, D.eval z = 0 → z.im ≠ 0) (k : ℕ) :
    ellClass D (AdjoinRoot.mk D A * ((1 + quotientIterate D Complex.I k) *
      AdjoinRoot.of D (2 : ℂ)⁻¹)) =
      ∑ z ∈ D.roots.toFinset, A.eval z / D.derivative.eval z *
        ((1 + iterate (-Complex.I * z) k) / 2) := by
  rw [← Finset.sum_coe_sort]
  simp only [ellClass, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hc (a : ℂ) : rootEvaluation D (AdjoinRoot.of D a) z = a := by
    rw [← AdjoinRoot.mk_C, rootEvaluation_mk, eval_C]
  simp only [map_mul, map_add, map_one, Pi.mul_apply, Pi.add_apply, Pi.one_apply,
    rootEvaluation_mk, hc, (quotientIterate_complex hne k).2, div_eq_mul_inv]
  ring

end

end PlanarHgas.Newton
