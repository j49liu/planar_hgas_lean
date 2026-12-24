import PlanarHgas.HermiteReduction
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Local expansions at the poles of a Hermite reduction. The primitive has
a finite principal part. Differentiating it contributes no simple-pole term. -/

namespace PlanarHgas.Hermite

open Polynomial Filter Topology

variable {z : ℂ} {A D G B P R : ℂ[X]}

private theorem analytic_quotient (U V : ℂ[X]) (hv : V.eval z ≠ 0) :
    AnalyticAt ℂ (fun t => U.eval t / V.eval t) z := by
  have ha (W : ℂ[X]) : AnalyticAt ℂ (fun t => W.eval t) z :=
    Differentiable.analyticAt (fun t => (W.hasDerivAt t).differentiableAt) z
  exact (ha U).div (ha V) hv

-- Remove the highest pole by subtracting c/(t-z)^m. The numerator
-- left after subtraction vanishes at z, so one factor cancels.
private theorem remove_pole (P V : ℂ[X]) (hv : V.eval z ≠ 0) :
    ∃ Q : ℂ[X], P = (X - C z) * Q + C (P.eval z / V.eval z) * V := by
  have h : X - C z ∣ P - C (P.eval z / V.eval z) * V := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_mul, eval_C, div_mul_cancel₀ _ hv, sub_self]
  obtain ⟨Q, hQ⟩ := h
  exact ⟨Q, sub_eq_iff_eq_add.mp hQ⟩

private theorem expansion (P V : ℂ[X]) (hv : V.eval z ≠ 0) (m : ℕ) :
    ∃ (U : ℂ[X]) (a : ℕ → ℂ), ∀ t : ℂ, t ≠ z → V.eval t ≠ 0 →
      P.eval t / ((t-z)^m * V.eval t) =
        (∑ j ∈ Finset.range m, a j / (t-z)^(j+1)) + U.eval t / V.eval t := by
  induction m generalizing P with
  | zero => exact ⟨P, 0, by simp⟩
  | succ m ih =>
    let c := P.eval z / V.eval z
    obtain ⟨Q, hQ⟩ := remove_pole P V hv
    obtain ⟨U, a, he⟩ := ih Q
    let b (j : ℕ) := if j < m then a j else c
    refine ⟨U, b, fun t ht hvt => ?_⟩
    have hsum : (∑ j ∈ Finset.range m, b j / (t-z)^(j+1)) =
        ∑ j ∈ Finset.range m, a j / (t-z)^(j+1) :=
      Finset.sum_congr rfl fun j hj => by rw [show b j = a j from if_pos (Finset.mem_range.mp hj)]
    rw [Finset.sum_range_succ, hsum, add_right_comm, ← he t ht hvt,
      show b m = c from if_neg (lt_irrefl _)]
    have hz := sub_ne_zero.mpr ht
    have heval : P.eval t = (t-z) * Q.eval t + c * V.eval t := by
      simpa only [eval_add, eval_mul, eval_sub, eval_X, eval_C] using congrArg (eval t) hQ
    rw [heval, pow_succ]
    field_simp

private theorem term_derivative (a : ℂ) (j : ℕ) {t : ℂ} (ht : t ≠ z) :
    HasDerivAt (fun u => a / (u-z)^(j+1))
      (-(j+1 : ℂ) * a / (t-z)^(j+2)) t := by
  have hz := sub_ne_zero.mpr ht
  convert! (hasDerivAt_const t a).fun_div (((hasDerivAt_id' t).sub_const z).fun_pow (j+1))
    (pow_ne_zero _ hz) using 1
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ _ (j+1), pow_succ _ j]
  field_simp
  ring

private theorem primitive_expansion (P G : ℂ[X]) (hg : G ≠ 0) (z : ℂ) :
    ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), AnalyticAt ℂ f z ∧
      ∀ᶠ t in 𝓝[≠] z, G.eval t ≠ 0 ∧
        (P.derivative.eval t * G.eval t - P.eval t * G.derivative.eval t) / G.eval t ^ 2 =
          (∑ j ∈ Finset.range (G.rootMultiplicity z), a j / (t-z)^(j+2)) + f t := by
  obtain ⟨V, he, hv⟩ := G.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg z
  have hvz : V.eval z ≠ 0 := fun h => hv (dvd_iff_isRoot.mpr h)
  obtain ⟨U, b, hsum⟩ := expansion P V hvz (G.rootMultiplicity z)
  let a (j : ℕ) := -(j+1 : ℂ) * b j
  let g (t : ℂ) := U.eval t / V.eval t
  have ha : AnalyticAt ℂ g z := analytic_quotient U V hvz
  refine ⟨a, deriv g, ha.deriv, ?_⟩
  have hG (t : ℂ) : G.eval t = (t-z) ^ (G.rootMultiplicity z) * V.eval t := by
    simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] using congrArg (eval t) he
  filter_upwards [self_mem_nhdsWithin, (V.hasDerivAt z).continuousAt.continuousWithinAt.eventually
    (eventually_ne_nhds hvz), ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
    with t ht hv hag
  have ht' : t ≠ z := ht
  have hgt : G.eval t ≠ 0 := by
    rw [hG]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ht')) hv
  refine ⟨hgt, ?_⟩
  apply ((P.hasDerivAt t).fun_div (G.hasDerivAt t) hgt).unique
  have ds := HasDerivAt.fun_sum (u := Finset.range (G.rootMultiplicity z))
    (fun j _ => term_derivative (b j) j ht')
  apply (ds.fun_add hag.differentiableAt.hasDerivAt).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds ht', (V.hasDerivAt t).continuousAt.eventually
    (eventually_ne_nhds hv)] with u hu hvu
  exact (congrArg (P.eval u / ·) (hG u)).trans (hsum u hu hvu)

private theorem simple_expansion (R B : ℂ[X]) (hb : B.Separable) (hz : B.eval z = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ t in 𝓝[≠] z, B.eval t ≠ 0 ∧
      R.eval t / B.eval t = (R.eval z / B.derivative.eval z) / (t-z) + g t := by
  obtain ⟨V, hV⟩ := dvd_iff_isRoot.mpr (show B.IsRoot z from hz)
  have hder : B.derivative.eval z = V.eval z := by
    rw [hV, derivative_mul, derivative_sub, derivative_X, derivative_C]
    simp
  have hv : V.eval z ≠ 0 := by
    rw [← hder, ← coe_aeval_eq_eval]
    exact hb.aeval_derivative_ne_zero (by rw [coe_aeval_eq_eval]; exact hz)
  obtain ⟨U, hu⟩ := remove_pole R V hv
  refine ⟨_, analytic_quotient U V hv, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (V.hasDerivAt z).continuousAt.continuousWithinAt.eventually
    (eventually_ne_nhds hv)] with t ht hvt
  have ht' : t - z ≠ 0 := sub_ne_zero.mpr ht
  have hvt' : V.eval t ≠ 0 := hvt
  have he : R.eval t = (t-z) * U.eval t + (R.eval z / V.eval z) * V.eval t := by
    simpa only [eval_add, eval_mul, eval_sub, eval_X, eval_C] using congrArg (eval t) hu
  rw [hder, hV, eval_mul, eval_sub, eval_X, eval_C, he]
  refine ⟨mul_ne_zero ht' hvt', ?_⟩
  field_simp
  ring

/-- At every root z of D, both quotients have the same coefficient
R(z)/B'(z) of (t-z)⁻¹. The original fraction may also have higher poles.
The two remainders are analytic at z, including when the residue is zero. -/
theorem Reduction.residue (h : Reduction A D G B P R) (hz : D.eval z = 0) :
    let c := R.eval z / B.derivative.eval z
    ∃ (a : ℕ → ℂ) (f g : ℂ → ℂ), AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧
      ∀ᶠ t in 𝓝[≠] z,
        A.eval t / D.eval t = c / (t-z) +
          (∑ j ∈ Finset.range (G.rootMultiplicity z), a j / (t-z)^(j+2)) + f t ∧
        R.eval t / B.eval t = c / (t-z) + g t := by
  intro c
  have hg : G ≠ 0 := ne_zero_of_degree_gt h.primitive
  have hb : B.eval z = 0 := by
    have he := h.same_roots (RingHom.id ℂ) z
    simp only [Polynomial.map_id] at he
    exact he.mpr hz
  obtain ⟨a, f, hf, he⟩ := primitive_expansion P G hg z
  obtain ⟨g, hg', he'⟩ := simple_expansion R B h.separable hb
  refine ⟨a, f + g, g, hf.add hg', hg', ?_⟩
  filter_upwards [he, he'] with t ht ht'
  have hd : D.eval t ≠ 0 := by rw [h.factor, eval_mul]; exact mul_ne_zero ht.1 ht'.1
  refine ⟨?_, ht'.2⟩
  rw [sub_eq_iff_eq_add.mp (h.eval_identity hd), ht.2, ht'.2, Pi.add_apply]
  unfold c
  ring

end PlanarHgas.Hermite
