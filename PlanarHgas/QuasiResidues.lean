import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The residue classes and homogeneous factorization of Lemma 8.3. -/

namespace PlanarHgas.Quasi

variable {p q a b i j : ℕ} {k : ℤ}

-- The congruence on weights determines each exponent separately.
theorem exponent_mod (hc : p.Coprime q)
    (h : p * i + q * j ≡ p * a + q * b [MOD p * q]) :
    i ≡ a [MOD q] ∧ j ≡ b [MOD p] := by
  have hx := h.of_mul_left p
  have hy := h.of_mul_right q
  rw [Nat.add_modulus_mul_modEq_iff, Nat.modEq_add_modulus_mul_iff] at hx
  rw [Nat.modulus_mul_add_modEq_iff, Nat.modEq_modulus_mul_add_iff] at hy
  exact ⟨hx.cancel_left_of_coprime hc.symm, hy.cancel_left_of_coprime hc⟩

/-- The residue pair exists uniquely for every integer weight, including
weights which have no nonnegative exponent representation. -/
theorem residues (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (k : ℤ) :
    ∃! r : Fin q × Fin p, ((p * r.1.val + q * r.2.val : ℕ) : ℤ) ≡ k [ZMOD ↑(p * q)] := by
  let f (r : Fin q × Fin p) : Fin (p * q) :=
    ⟨(p * r.1.val + q * r.2.val) % (p * q), Nat.mod_lt _ (Nat.mul_pos hp hq)⟩
  have hinj : Function.Injective f := by
    intro r s he
    obtain ⟨hx, hy⟩ := exponent_mod (i := r.1.val) (j := r.2.val)
      (a := s.1.val) (b := s.2.val) hc (congrArg Fin.val he)
    exact Prod.ext (Fin.ext (hx.eq_of_lt_of_lt r.1.isLt s.1.isLt))
      (Fin.ext (hy.eq_of_lt_of_lt r.2.isLt s.2.isLt))
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simp [Nat.mul_comm]⟩).2
  obtain ⟨d, hd, hdk⟩ := Int.existsUnique_equiv_nat k
    (show (0 : ℤ) < ↑(p * q) by exact_mod_cast Nat.mul_pos hp hq)
  have hd' : d < p * q := by exact_mod_cast hd
  obtain ⟨r, hr⟩ := hsurj ⟨d, hd'⟩
  have hr' : p * r.1.val + q * r.2.val ≡ d [MOD p * q] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hd']
    exact congrArg Fin.val hr
  have hkr := (Int.natCast_modEq_iff.mpr hr').trans hdk
  refine ⟨r, hkr, fun s hs => hinj (Fin.ext ?_)⟩
  exact Int.natCast_modEq_iff.mp (hs.trans hkr.symm)

/-- Exact decomposition of a monomial. The residual degree is the sum
of the two quotient exponents. -/
theorem exponents (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (ha : a < q) (hb : b < p)
    (hk : ((p * a + q * b : ℕ) : ℤ) ≡ k [ZMOD ↑(p * q)])
    (he : ((p * i + q * j : ℕ) : ℤ) = k) :
    i = a + q * (i / q) ∧ j = b + p * (j / p) ∧
    k = ↑(p * a + q * b) + ↑(p * q * (i / q + j / p)) ∧
    (k - ↑(p * a + q * b)).toNat / (p * q) = i / q + j / p := by
  have he' : ((p * i + q * j : ℕ) : ℤ) ≡ k [ZMOD ↑(p * q)] := he ▸ Int.ModEq.refl _
  obtain ⟨hx, hy⟩ := exponent_mod hc (Int.natCast_modEq_iff.mp (he'.trans hk.symm))
  have hi : i = a + q * (i / q) := by
    have h : i % q = a := (show i % q = a % q from hx).trans (Nat.mod_eq_of_lt ha)
    exact (by simpa only [h] using (Nat.mod_add_div i q).symm)
  have hj : j = b + p * (j / p) := by
    have h : j % p = b := (show j % p = b % p from hy).trans (Nat.mod_eq_of_lt hb)
    exact (by simpa only [h] using (Nat.mod_add_div j p).symm)
  have hdeg : k = ↑(p * a + q * b) + ↑(p * q * (i / q + j / p)) := by
    rw [← he, ← Nat.cast_add]
    congr 1
    conv_lhs => rw [hi, hj]
    ring
  refine ⟨hi, hj, hdeg, ?_⟩
  rw [hdeg, add_sub_cancel_left, Int.toNat_natCast, Nat.mul_div_cancel_left _ (Nat.mul_pos hp hq)]

abbrev Component := ℝ → ℝ → ℝ

/-- A sum of real monomials of one prescribed weight. The empty sum
has every weight. -/
inductive Weight (p q : ℕ) (k : ℤ) : Component → Prop
  | zero : Weight p q k 0
  | monomial (c : ℝ) (i j : ℕ) (he : ((p * i + q * j : ℕ) : ℤ) = k) :
      Weight p q k (fun x y => c * x ^ i * y ^ j)
  | add {f g} : Weight p q k f → Weight p q k g → Weight p q k (f + g)

abbrev Homogeneous (d : ℕ) (f : Component) := Weight 1 1 d f

variable {f : Component}

theorem Weight.sum {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (c : ι → ℝ)
    (h : ∀ i ∈ s, ((p * a i + q * b i : ℕ) : ℤ) = k) :
    Weight p q k (fun x y => ∑ i ∈ s, c i * x ^ a i * y ^ b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Weight.zero (p := p) (q := q) (k := k))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (Weight.monomial (c i) _ _ (h i (Finset.mem_insert_self _ _))).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Weight.continuous (hf : Weight p q k f) :
    Continuous (fun z : ℝ × ℝ => f z.1 z.2) := by
  induction hf with
  | zero => exact continuous_const
  | monomial => fun_prop
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem Weight.scale {d : ℕ} (hf : Weight p q d f) (r x y : ℝ) :
    f (r ^ p * x) (r ^ q * y) = r ^ d * f x y := by
  induction hf with
  | zero => simp
  | monomial c i j he =>
    have h := Nat.cast_injective (R := ℤ) he
    dsimp only
    rw [mul_pow, mul_pow, ← h, pow_add, pow_mul, pow_mul]
    ring
  | add _ _ h₁ h₂ => simp only [Pi.add_apply, h₁, h₂, mul_add]

theorem Homogeneous.scale {d : ℕ} (hf : Homogeneous d f) (r x y : ℝ) :
    f (r * x) (r * y) = r ^ d * f x y := by
  simpa only [pow_one] using Weight.scale hf r x y

theorem Weight.factor (hf : Weight p q k f) (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (ha : a < q) (hb : b < p) (hk : ((p * a + q * b : ℕ) : ℤ) ≡ k [ZMOD ↑(p * q)]) :
    let d := (k - ↑(p * a + q * b)).toNat / (p * q)
    ∃ g : Component, Homogeneous d g ∧
      (f ≠ 0 → k = ↑(p * a + q * b) + ↑(p * q * d)) ∧
      ∀ x y, f x y = x ^ a * y ^ b * g (x ^ q) (y ^ p) := by
  intro d
  induction hf with
  | zero => exact ⟨0, Weight.zero, fun h => (h rfl).elim, by simp⟩
  | monomial c i j he =>
    obtain ⟨hi, hj, hdeg, hd⟩ := exponents hp hq hc ha hb hk he
    change d = _ at hd
    refine ⟨_, Weight.monomial c (i / q) (j / p) (by simp [hd]), ?_, ?_⟩
    · intro _
      rw [hd]
      exact hdeg
    · intro x y
      dsimp only
      conv_lhs => rw [hi, hj, pow_add, pow_add, pow_mul, pow_mul]
      ring
  | @add f g _ _ h₁ h₂ =>
    obtain ⟨F, hF, hdF, heF⟩ := h₁
    obtain ⟨G, hG, hdG, heG⟩ := h₂
    refine ⟨F + G, hF.add hG, ?_, ?_⟩
    · intro hne
      by_cases h : f = 0
      · exact hdG (by simpa [h] using hne)
      · exact hdF h
    · intro x y
      simp only [Pi.add_apply, heF, heG, mul_add]

theorem Weight.factor_at {d : ℕ} (hf : Weight p q k f)
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (ha : a < q) (hb : b < p)
    (he : k = ↑(p * a + q * b) + ↑(p * q * d)) :
    ∃ g : Component, Homogeneous d g ∧
      ∀ x y, f x y = x ^ a * y ^ b * g (x ^ q) (y ^ p) := by
  have hk : ((p * a + q * b : ℕ) : ℤ) ≡ k [ZMOD ↑(p * q)] := by
    rw [he, Int.left_modEq_add_iff, Nat.cast_mul (p * q)]
    exact dvd_mul_right _ _
  obtain ⟨g, hg, _, hfg⟩ := hf.factor hp hq hc ha hb hk
  rw [he, add_sub_cancel_left, Int.toNat_natCast,
    Nat.mul_div_cancel_left _ (Nat.mul_pos hp hq)] at hg
  exact ⟨g, hg, hfg⟩

theorem Weight.times (hf : Weight p q k f) (m n : ℕ) (c : ℝ) :
    Weight p q (↑(p * m + q * n) + k) (fun x y => c * x ^ m * y ^ n * f x y) := by
  induction hf with
  | zero => simpa using (Weight.zero (p := p) (q := q) (k := ↑(p * m + q * n) + k))
  | monomial r i j he =>
    have h := Weight.monomial (p := p) (q := q) (k := ↑(p * m + q * n) + k)
      (c * r) (m + i) (n + j) (by rw [← he]; push_cast; ring)
    convert! h using 1
    funext x y
    simp only [pow_add]
    ring
  | add _ _ h₁ h₂ =>
    convert! h₁.add h₂ using 1
    funext x y
    simp only [Pi.add_apply, mul_add]

end PlanarHgas.Quasi
