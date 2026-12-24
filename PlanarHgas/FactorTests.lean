import PlanarHgas.FactorChart
import PlanarHgas.Arithmetic

/-! Existential certificates for either answer in the rotating case. -/
namespace PlanarHgas
open Polynomial MeasureTheory

variable {d : ℕ} (a b : Fin (d + 1) → ℝ)

def FactorWitness (U W : ℂ[X]) : Prop :=
  let A := polyA d a b
  let D := polyD d a b
  let m := (d+3)/2
  U.Monic ∧ U.natDegree = m ∧ (∀ z ∈ U.roots, 0 < z.im) ∧ W.natDegree < m ∧
    D.map Complex.ofRealHom = C (D.leadingCoeff : ℂ) * (U * coeffConj U) ∧
    A.map Complex.ofRealHom = C (D.leadingCoeff : ℂ) * (W * coeffConj U + coeffConj W * U)

noncomputable def factorSign (W : ℂ[X]) :=
  (polyB d a b).eval 0 * (W.coeff ((d+3)/2 - 1)).im

private theorem oriented_scale {b y : ℝ} (hb : b ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      -(if 0 < b then 1 else -1 : ℝ) * (-2 * Real.pi * y) = c * (b * y) := by
  rcases hb.lt_or_gt with h | h
  · refine ⟨2 * Real.pi / (-b), div_pos (by positivity) (neg_pos.mpr h), ?_⟩
    rw [if_neg h.not_gt]
    field_simp
  · refine ⟨2 * Real.pi / b, div_pos (by positivity) h, ?_⟩
    rw [if_pos h]
    field_simp

theorem factor_tests (hd : Odd d)
    (hne : ∀ θ, angular (dense d a) (dense d b) θ ≠ 0) :
    let V := field (dense d a) (dense d b)
    (∃ U W, FactorWitness a b U W) ∧
    ∀ U W, FactorWitness a b U W →
      (GAS V ↔ 0 < factorSign a b W) ∧
      (Lyapunov V ↔ 0 ≤ factorSign a b W) ∧ (Centre V ↔ factorSign a b W = 0) := by
  let m := (d+3)/2
  obtain ⟨hb,_,hd',_,hn,_⟩ := dense_tangent hd a b hne
  have hdim : d + 3 = 2*m := by obtain ⟨_,_⟩ := hd; unfold m; omega
  have hdeg := hd'.trans hdim
  have ha : (polyA d a b).natDegree ≤ 2*m-2 := by
    have := polyA_natDegree_le d a b
    omega
  constructor
  · obtain ⟨U,⟨hu,hdu,hup,hD,⟨W,⟨hw,hA⟩,_⟩⟩,_⟩ :=
      factor_certificate (by omega) hdeg ha hn
    exact ⟨U,W,hu,hdu,hup,hw,hD,hA⟩
  · rintro U W ⟨hu,hdu,hup,hw,hD,hA⟩
    obtain ⟨c,hc,he⟩ := oriented_scale (y := (W.coeff (m-1)).im) hb
    have ht := dense_rotating_tests hd.pos a b hne
    dsimp only at ht
    simp_rw [mul_div_assoc (-(if 0 < (polyB d a b).eval 0 then 1 else -1 : ℝ)),
      integral_const_mul, factor_integral hdeg ha hu hdu hup hw hD hA, he,
      mul_pos_iff_of_pos_left hc, mul_nonneg_iff_of_pos_left hc,
      mul_eq_zero, or_iff_right hc.ne'] at ht
    rw [← mul_eq_zero] at ht
    exact ht

theorem rotating_not_gas_factor (hd : Odd d)
    (hne : ∀ θ, angular (dense d a) (dense d b) θ ≠ 0) :
    ¬ GAS (field (dense d a) (dense d b)) ↔
      ∃ U W, FactorWitness a b U W ∧ factorSign a b W ≤ 0 := by
  obtain ⟨⟨U,W,hw⟩,ht⟩ := factor_tests a b hd hne
  constructor
  · intro h
    exact ⟨U,W,hw,le_of_not_gt (mt (ht U W hw).1.mpr h)⟩
  · rintro ⟨U,W,h,hneg⟩ hg
    exact hneg.not_gt ((ht U W h).1.mp hg)

end PlanarHgas
