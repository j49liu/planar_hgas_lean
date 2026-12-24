import PlanarHgas.HermiteLinear

/-! The algebraic part of Lemma 6.2. The argument is over the coefficient
field itself and keeps the degree gap of two required for integration. -/

namespace PlanarHgas.Hermite

open Polynomial

variable {K : Type*} [Field K] {A D G B P R : K[X]}

/-- Polynomial data for A/D = (P/G)' + R/B. Divisibility in both directions
up to a power ensures D and B have the same roots in every extension. -/
structure Reduction (A D G B P R : K[X]) : Prop where
  factor : D = G * B
  cover : ∃ n : ℕ, D ∣ B ^ n
  separable : B.Separable
  primitive : P.degree < G.degree
  proper : R.degree < B.degree
  identity : A * G = (P.derivative * G - P * G.derivative) * B + R * G ^ 2
  gap : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree →
    R = 0 ∨ R.natDegree + 2 ≤ B.natDegree

theorem Reduction.same_roots (h : Reduction A D G B P R) {L : Type*} [Field L]
    (f : K →+* L) (z : L) : (B.map f).eval z = 0 ↔ (D.map f).eval z = 0 := by
  rw [eval_map, eval_map]
  constructor
  · exact eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f z (h.factor ▸ dvd_mul_left _ _)
  · intro hz
    obtain ⟨n, hn⟩ := h.cover
    have hp := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f z hn hz
    rw [eval₂_pow] at hp
    by_contra hne
    exact pow_ne_zero n hne hp

theorem Reduction.map (h : Reduction A D G B P R) {L : Type*} [Field L] (f : K →+* L) :
    Reduction (A.map f) (D.map f) (G.map f) (B.map f) (P.map f) (R.map f) := by
  refine ⟨by rw [h.factor, Polynomial.map_mul], ?_, h.separable.map, ?_, ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := h.cover
    exact ⟨n, by simpa only [Polynomial.map_pow] using Polynomial.map_dvd f hn⟩
  · simpa only [degree_map] using h.primitive
  · simpa only [degree_map] using h.proper
  · simpa only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, derivative_map] using congrArg (Polynomial.map f) h.identity
  · simpa only [Polynomial.map_eq_zero, natDegree_map] using h.gap

theorem Reduction.eval_identity (h : Reduction A D G B P R) {t : K} (ht : D.eval t ≠ 0) :
    A.eval t / D.eval t - R.eval t / B.eval t =
      (P.derivative.eval t * G.eval t - P.eval t * G.derivative.eval t) / G.eval t ^ 2 := by
  rw [h.factor, eval_mul] at ht ⊢
  obtain ⟨hg, hb⟩ := mul_ne_zero_iff.mp ht
  have he := congrArg (eval t) h.identity
  simp only [eval_mul, eval_add, eval_sub, eval_pow] at he
  field_simp
  linear_combination he

-- The derivative of a proper fraction P/G has a degree gap of at least two.
private theorem derivative_gap (hp : P ≠ 0) (hdeg : P.degree < G.degree) :
    (P.derivative * G - P * G.derivative).natDegree + 2 ≤ 2 * G.natDegree := by
  have h := natDegree_lt_natDegree hp hdeg
  have hg := natDegree_derivative_lt (show G.natDegree ≠ 0 by omega)
  have hright : (P * G.derivative).natDegree ≤ P.natDegree + G.derivative.natDegree :=
    natDegree_mul_le
  by_cases hc : P.natDegree = 0
  · have hz : P.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hc, derivative_C]
    rw [hz, zero_mul, zero_sub, natDegree_neg]
    omega
  have hleft := natDegree_derivative_lt hc
  have hsub := (natDegree_sub_le (P.derivative * G) (P * G.derivative)).trans
    (max_le_max natDegree_mul_le hright)
  omega

-- In the cleared identity, bound the degree of R G² by those of the other
-- two summands. The cases j = 1 and j = 2 give properness and integrability.
private theorem transfer_gap (hg : G ≠ 0) (hdeg : P.degree < G.degree)
    (hid : A * G = (P.derivative * G - P * G.derivative) * B + R * G ^ 2)
    {j : ℕ} (hj : j ≤ 2) (ha : A.natDegree + j ≤ G.natDegree + B.natDegree)
    (hr : R ≠ 0) : R.natDegree + j ≤ B.natDegree := by
  have hleft : (A * G).natDegree ≤ A.natDegree + G.natDegree := natDegree_mul_le
  have hright : ((P.derivative * G - P * G.derivative) * B).natDegree + j ≤
      2 * G.natDegree + B.natDegree := by
    by_cases hp : P = 0
    · simp only [hp, map_zero, zero_mul, sub_zero, natDegree_zero]
      omega
    have h := derivative_gap hp hdeg
    exact (Nat.add_le_add_right natDegree_mul_le j).trans (by omega)
  have hbound := natDegree_sub_le (A * G) ((P.derivative * G - P * G.derivative) * B)
  rw [show A * G - (P.derivative * G - P * G.derivative) * B = R * G ^ 2 by
        rw [hid, add_sub_cancel_left],
      natDegree_mul hr (pow_ne_zero _ hg), natDegree_pow] at hbound
  omega

/-- Hermite reduction needs no field extension. In particular, rational
inputs have rational witnesses P, G, R, B satisfying the cleared identity. -/
theorem reduce [CharZero K] (hd : D ≠ 0) (ha : A.degree < D.degree) :
    ∃ G B P R : K[X], Reduction A D G B P R := by
  obtain ⟨B, n, hb, ⟨G, hfac⟩, hcover⟩ := exists_squarefree_dvd_pow_of_ne_zero hd
  rw [mul_comm] at hfac
  have hg : G ≠ 0 := left_ne_zero_of_mul (hfac ▸ hd)
  have hs := PerfectField.separable_iff_squarefree.mpr hb
  have hgB : G ∣ B ^ n := (show G ∣ D by rw [hfac]; exact dvd_mul_right _ _).trans hcover
  by_cases ha0 : A = 0
  · refine ⟨G, B, 0, 0, hfac, ⟨n, hcover⟩, hs, ?_, ?_, by simp [ha0], fun _ => Or.inl rfl⟩
    · simp [degree_eq_natDegree hg]
    · simp [degree_eq_natDegree hb.ne_zero]
  obtain ⟨P, R, hp, hid⟩ := solve A hg hb hgB
  refine ⟨G, B, P, R, hfac, ⟨n, hcover⟩, hs, hp, ?_, hid, ?_⟩
  · by_cases hr : R = 0
    · simp [hr, degree_eq_natDegree hb.ne_zero]
    have h := natDegree_lt_natDegree ha0 ha
    rw [hfac, natDegree_mul hg hb.ne_zero] at h
    exact degree_lt_degree (transfer_gap hg hp hid (j := 1) (by decide) h hr)
  · intro hgap
    have h := hgap.resolve_left ha0
    rw [hfac, natDegree_mul hg hb.ne_zero] at h
    exact or_iff_not_imp_left.mpr (transfer_gap hg hp hid le_rfl h)

end PlanarHgas.Hermite
