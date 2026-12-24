import PlanarHgas.QuasiRotation
import Mathlib.Data.Sign.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-! Axis and slope tests for angular equilibria in Lemma 8.7. -/
namespace PlanarHgas.Quasi
open SignType

variable {p q n : ℕ} {P Q F : Component} {x y η t ε : ℝ}

private theorem axis_pow (hn : 0 < n) (he : η ^ 2 = 1) : η ^ (2*n-1) = η := by
  have hη : η ≠ 0 := by intro h; simp [h] at he
  apply mul_right_cancel₀ hη
  rw [pow_sub_one_mul (by omega : 2*n ≠ 0), pow_mul, ← sq, he, one_pow]

theorem vertical_axis (hp : 0 < p) (hq : 0 < q) (he : η ^ 2 = 1) :
    OnS p q 0 η ∧ (K p q P Q 0 η = 0 ↔ P 0 η = 0) ∧
      N p q P Q 0 η / (p * q : ℝ) = η * Q 0 η / q := by
  have hη : η ≠ 0 := by intro h; simp [h] at he
  refine ⟨?_, ?_, ?_⟩
  · rw [OnS, zero_pow (by omega : 2*q ≠ 0), pow_mul, he, one_pow, zero_add]
  · simp [K, hη, hq.ne']
  · rw [N, axis_pow hp he, zero_pow (by omega : 2*q-1 ≠ 0), mul_zero, zero_mul, zero_add]
    field_simp

theorem horizontal_axis (hp : 0 < p) (hq : 0 < q) (he : η ^ 2 = 1) :
    OnS p q η 0 ∧ (K p q P Q η 0 = 0 ↔ Q η 0 = 0) ∧
      N p q P Q η 0 / (p * q : ℝ) = η * P η 0 / p := by
  have hη : η ≠ 0 := by intro h; simp [h] at he
  refine ⟨?_, ?_, ?_⟩
  · rw [OnS, zero_pow (by omega : 2*p ≠ 0), pow_mul, he, one_pow, add_zero]
  · simp [K, hη, hp.ne']
  · rw [N, axis_pow hq he, zero_pow (by omega : 2*p-1 ≠ 0), mul_zero, zero_mul, add_zero]
    field_simp

/-- The residual powers and homogeneous form in the decomposition of a
weighted polynomial. This also permits the zero form. -/
structure Factor (p q : ℕ) (F : Component) where
  e : ℕ
  f : ℕ
  m : ℕ
  H : Component
  homogeneous : Homogeneous m H
  expansion : ∀ x y, F x y = x ^ e * y ^ f * H (x ^ q) (y ^ p)

theorem Weight.has_factor {k : ℤ} (h : Weight p q k F)
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) : Nonempty (Factor p q F) := by
  obtain ⟨⟨e,f⟩, he, _⟩ := residues hp hq hc k
  obtain ⟨H, hH, _, hF⟩ := h.factor hp hq hc e.isLt f.isLt he
  exact ⟨⟨_, _, _, H, hH, hF⟩⟩

theorem angular_radial_factors {δ : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q) :
    Nonempty (Factor p q (K p q P Q)) ∧ Nonempty (Factor p q (N p q P Q)) :=
  ⟨(weight_K hP hQ).has_factor hp hq hc, (weight_N hp hq hP hQ).has_factor hp hq hc⟩

theorem Factor.off_axis (L : Factor p q F) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : y ^ p = x ^ q * t) :
    (F x y = 0 ↔ L.H 1 t = 0) ∧
    sign (F x y) = sign x ^ L.e * sign y ^ L.f * sign (x ^ q) ^ L.m * sign (L.H 1 t) := by
  have hd := Homogeneous.scale L.homogeneous (x ^ q) 1 t
  rw [mul_one] at hd
  rw [L.expansion, ht, hd]
  constructor
  · simp [hx, hy]
  · simp only [sign_mul, sign_pow, mul_assoc]

theorem Factor.negative_on_circle (L : Factor p q F) (hp : 0 < p) (hq : 0 < q) :
    (∀ x y, OnS p q x y → F x y < 0) ↔
    L.e = 0 ∧ L.f = 0 ∧
    ∀ X Y : ℝ, X^2 + Y^2 = 1 → (Even q → 0 ≤ X) → (Even p → 0 ≤ Y) → L.H X Y < 0 := by
  constructor
  · intro h
    have he : L.e = 0 := by
      by_contra hn
      have h₁ := h 0 1 ((vertical_axis (P := F) (Q := F) hp hq (one_pow 2)).1)
      simp [L.expansion, zero_pow hn] at h₁
    have hf : L.f = 0 := by
      by_contra hn
      have h₁ := h 1 0 ((horizontal_axis (P := F) (Q := F) hp hq (one_pow 2)).1)
      simp [L.expansion, zero_pow hn] at h₁
    refine ⟨he, hf, ?_⟩
    intro X Y hs hX hY
    obtain ⟨a, b, hab, rfl, rfl⟩ := (circle_image hp hq X Y).mpr ⟨hs, hX, hY⟩
    simpa [L.expansion, he, hf] using h a b hab
  · rintro ⟨he, hf, hh⟩ a b hab
    simpa [L.expansion, he, hf] using hh _ _ (onS_iff.mp hab)
      (fun h => h.pow_nonneg a) (fun h => h.pow_nonneg b)

/-- Zero angular numerator makes every point of the weighted circle
an angular equilibrium. -/
theorem zero_angular (hp : 0 < p) (hq : 0 < q)
    (hK : K p q P Q = 0) (L : Factor p q (N p q P Q)) :
    (∀ x y, OnS p q x y → K p q P Q x y = 0 → N p q P Q x y < 0) ↔
    L.e = 0 ∧ L.f = 0 ∧
    ∀ X Y : ℝ, X^2 + Y^2 = 1 → (Even q → 0 ≤ X) → (Even p → 0 ≤ Y) → L.H X Y < 0 := by
  rw [← L.negative_on_circle hp hq]
  simp [hK]

theorem zero_radial (hN : N p q P Q = 0) (x y : ℝ) :
    N p q P Q x y / (p * q : ℝ) = 0 := by simp [hN]

-- With t nonzero, ε t > 0 is equivalent to ε sgn(t) = 1.
def Admissible (p q : ℕ) (ε t : ℝ) :=
  t ≠ 0 ∧ ε ^ 2 = 1 ∧ (Even q → ε = 1) ∧ (Even p → 0 < ε * t)

theorem slope_preimage (hp : 0 < p) (hq : 0 < q) :
    (∃ x y : ℝ, OnS p q x y ∧ x ≠ 0 ∧ y ≠ 0 ∧
      x ^ q = ε / Real.sqrt (1 + t^2) ∧ y ^ p = x ^ q * t) ↔ Admissible p q ε t := by
  have h : 0 < 1 + t^2 := by positivity
  have hs : 0 < Real.sqrt (1 + t^2) := by positivity
  constructor
  · rintro ⟨x, y, hxy, hx, hy, he, ht⟩
    have h₁ : ε = x ^ q * Real.sqrt (1 + t^2) := ((eq_div_iff hs.ne').mp he).symm
    have h₂ : ε ^ 2 = 1 := by
      have hc := onS_iff.mp hxy
      rw [ht] at hc
      rw [h₁, mul_pow, Real.sq_sqrt h.le]
      nlinarith only [hc]
    refine ⟨fun h₀ => (pow_ne_zero p hy) (by rw [ht, h₀, mul_zero]), h₂, ?_, ?_⟩
    · intro heq
      have hpos : 0 ≤ ε := h₁.symm ▸ mul_nonneg (heq.pow_nonneg x) hs.le
      exact (sq_eq_one_iff.mp h₂).resolve_right (by linarith)
    · intro hep
      rw [h₁, mul_right_comm, ← ht]
      exact mul_pos (lt_of_le_of_ne (hep.pow_nonneg y) (pow_ne_zero _ hy).symm) hs
  · rintro ⟨ht, he, hq', hp'⟩
    have hn : ε ≠ 0 := by intro hy; simp [hy] at he
    let X := ε / Real.sqrt (1 + t^2)
    have hX : X ≠ 0 := div_ne_zero hn hs.ne'
    have hc : X ^ 2 + (X * t) ^ 2 = 1 := by
      rw [mul_pow]
      unfold X
      rw [div_pow, Real.sq_sqrt h.le, he]
      field_simp
    have hX' (hqe : Even q) : 0 ≤ X := by
      unfold X
      rw [hq' hqe]
      positivity
    have hY' (hpe : Even p) : 0 ≤ X * t := by
      rw [show X * t = ε * t / Real.sqrt (1 + t^2) by unfold X; ring]
      exact (div_pos (hp' hpe) hs).le
    obtain ⟨x, y, hxy, hx, hy⟩ := (circle_image hp hq X (X*t)).mpr ⟨hc, hX', hY'⟩
    refine ⟨x, y, hxy, ?_, ?_, hx, by rw [hx, hy]⟩
    · intro hz
      exact hX (by rw [← hx, hz, zero_pow hq.ne'])
    · intro hz
      exact mul_ne_zero hX ht (by rw [← hy, hz, zero_pow hp.ne'])

theorem slope_of_off_axis (hp : 0 < p) (hq : 0 < q) (hs : OnS p q x y)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ ε t : ℝ, Admissible p q ε t ∧ x ^ q = ε / Real.sqrt (1 + t^2) ∧ y ^ p = x ^ q * t := by
  let t := y ^ p / x ^ q
  let ε := x ^ q * Real.sqrt (1 + t^2)
  have he : x ^ q = ε / Real.sqrt (1 + t^2) :=
    (mul_div_cancel_right₀ _ (by positivity : Real.sqrt (1 + t^2) ≠ 0)).symm
  have ht : y ^ p = x ^ q * t := (mul_div_cancel₀ _ (pow_ne_zero _ hx)).symm
  exact ⟨ε, t, (slope_preimage hp hq).mp ⟨x, y, hs, hx, hy, he, ht⟩, he, ht⟩

private theorem with_sign (hx : x ≠ 0) (s : SignType) (hs : s ^ n = sign (x ^ n)) :
    ∃ y : ℝ, y ^ n = x ^ n ∧ sign y = s := by
  refine ⟨(s : ℝ) * |x|, ?_, ?_⟩
  · rw [mul_pow, ← SignType.coe_pow, hs, ← abs_pow, sign_mul_abs]
  · rw [sign_mul, sign_pos (abs_pos.mpr hx), mul_one]
    cases s <;> norm_num [sign_apply]

private theorem sign_chart (he : x ^ q = ε / Real.sqrt (1 + t^2)) :
    sign (x ^ q) = sign ε := by
  rw [he, div_eq_mul_inv, sign_mul, sign_pos (by positivity : 0 < (Real.sqrt (1 + t^2))⁻¹),
    mul_one]

/-- Every sign pair admitted by the coordinate powers occurs. -/
theorem sign_preimage (hp : 0 < p) (hq : 0 < q) (ha : Admissible p q ε t) (s r : SignType)
    (hs : s ^ q = sign ε) (hr : r ^ p = sign ε * sign t) :
    ∃ x y : ℝ, OnS p q x y ∧ x ≠ 0 ∧ y ≠ 0 ∧
      x ^ q = ε / Real.sqrt (1 + t^2) ∧ y ^ p = x ^ q * t ∧ sign x = s ∧ sign y = r := by
  obtain ⟨x, y, hxy, hx, hy, he, ht⟩ := (slope_preimage hp hq).mpr ha
  obtain ⟨a, ha', hsa⟩ := with_sign hx s (hs.trans (sign_chart he).symm)
  obtain ⟨b, hb', hsb⟩ := with_sign (n := p) hy r (by rw [ht, sign_mul, sign_chart he, hr])
  refine ⟨a, b, ?_, ?_, ?_, ha'.trans he, by rw [hb', ha', ht], hsa, hsb⟩
  · rw [onS_iff, ha', hb']
    exact onS_iff.mp hxy
  · intro h₀
    exact pow_ne_zero _ hx (by rw [← ha', h₀, zero_pow hq.ne'])
  · intro h₀
    exact pow_ne_zero _ hy (by rw [← hb', h₀, zero_pow hp.ne'])

private theorem axis_unit (hn : 0 < n) (he : η ^ (2*n) = 1) : η ^ 2 = 1 := by
  apply (pow_left_inj₀ (sq_nonneg _) zero_le_one hn.ne').mp
  rw [← pow_mul, he, one_pow]

theorem rotating_iff_slopes (hp : 0 < p) (hq : 0 < q) (L : Factor p q (K p q P Q)) :
    Rotating p q P Q ↔
    (∀ η : ℝ, η ^ 2 = 1 → P 0 η ≠ 0 ∧ Q η 0 ≠ 0) ∧
    (∀ ε t : ℝ, Admissible p q ε t → L.H 1 t ≠ 0) := by
  constructor
  · intro h
    constructor
    · intro η he
      obtain ⟨hv, hv', _⟩ := vertical_axis (P := P) (Q := Q) hp hq he
      obtain ⟨hh, hh', _⟩ := horizontal_axis (P := P) (Q := Q) hp hq he
      exact ⟨fun hz => h _ _ hv (hv'.mpr hz), fun hz => h _ _ hh (hh'.mpr hz)⟩
    · intro ε t ha hz
      obtain ⟨x, y, hxy, hx, hy, _, ht⟩ := (slope_preimage hp hq).mpr ha
      exact h _ _ hxy ((L.off_axis hx hy ht).1.mpr hz)
  · rintro ⟨ha, hr⟩ x y hxy hz
    by_cases hx : x = 0
    · subst x
      rw [OnS, zero_pow (by omega : 2*q ≠ 0), zero_add] at hxy
      have he := axis_unit hp hxy
      exact (ha y he).1 ((vertical_axis hp hq he).2.1.mp hz)
    by_cases hy : y = 0
    · subst y
      rw [OnS, zero_pow (by omega : 2*p ≠ 0), add_zero] at hxy
      have he := axis_unit hq hxy
      exact (ha x he).2 ((horizontal_axis hp hq he).2.1.mp hz)
    obtain ⟨ε, t, hs, _, ht⟩ := slope_of_off_axis hp hq hxy hx hy
    exact hr ε t hs ((L.off_axis hx hy ht).1.mp hz)

/-- Test all angular equilibria by the two axis tests and one chart
with all compatible signs. The statement permits zero forms. -/
theorem negative_iff_slopes (hp : 0 < p) (hq : 0 < q)
    (L : Factor p q (K p q P Q)) (M : Factor p q (N p q P Q)) :
    (∀ x y, OnS p q x y → K p q P Q x y = 0 → N p q P Q x y < 0) ↔
    (∀ η : ℝ, η ^ 2 = 1 →
      (P 0 η = 0 → η * Q 0 η / q < 0) ∧ (Q η 0 = 0 → η * P η 0 / p < 0)) ∧
    (∀ ε t : ℝ, Admissible p q ε t → L.H 1 t = 0 → ∀ s r : SignType,
      s ^ q = sign ε → r ^ p = sign ε * sign t →
      s ^ M.e * r ^ M.f * sign ε ^ M.m * sign (M.H 1 t) = -1) := by
  have hd : 0 < (p * q : ℝ) := by positivity
  constructor
  · intro h
    constructor
    · intro η he
      obtain ⟨hv, hv', hv''⟩ := vertical_axis (P := P) (Q := Q) hp hq he
      obtain ⟨hh, hh', hh''⟩ := horizontal_axis (P := P) (Q := Q) hp hq he
      rw [← hv'', ← hh'']
      exact ⟨fun hz => div_neg_of_neg_of_pos (h _ _ hv (hv'.mpr hz)) hd,
        fun hz => div_neg_of_neg_of_pos (h _ _ hh (hh'.mpr hz)) hd⟩
    · intro ε t ha hz s r hs hr
      obtain ⟨x, y, hxy, hx, hy, he, ht, hxs, hyr⟩ := sign_preimage hp hq ha s r hs hr
      have hneg := sign_neg (h _ _ hxy ((L.off_axis hx hy ht).1.mpr hz))
      rw [(M.off_axis hx hy ht).2, sign_chart he, hxs, hyr] at hneg
      exact hneg
  · rintro ⟨ha, hr⟩ x y hxy hz
    by_cases hx : x = 0
    · subst x
      rw [OnS, zero_pow (by omega : 2*q ≠ 0), zero_add] at hxy
      have he := axis_unit hp hxy
      obtain ⟨_, h₁, h₂⟩ := vertical_axis (P := P) (Q := Q) hp hq he
      have hv := (ha y he).1 (h₁.mp hz)
      rw [← h₂, div_lt_iff₀ hd, zero_mul] at hv
      exact hv
    by_cases hy : y = 0
    · subst y
      rw [OnS, zero_pow (by omega : 2*p ≠ 0), add_zero] at hxy
      have he := axis_unit hq hxy
      obtain ⟨_, h₁, h₂⟩ := horizontal_axis (P := P) (Q := Q) hp hq he
      have hh := (ha x he).2 (h₁.mp hz)
      rw [← h₂, div_lt_iff₀ hd, zero_mul] at hh
      exact hh
    obtain ⟨ε, t, hs, he, ht⟩ := slope_of_off_axis hp hq hxy hx hy
    rw [← sign_eq_neg_one_iff, (M.off_axis hx hy ht).2, sign_chart he]
    apply hr ε t hs ((L.off_axis hx hy ht).1.mp hz)
    · rw [← sign_pow, sign_chart he]
    · rw [← sign_pow, ht, sign_mul, sign_chart he]

end PlanarHgas.Quasi
