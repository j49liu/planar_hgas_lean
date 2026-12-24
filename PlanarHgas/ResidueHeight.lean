import PlanarHgas.ResidueScaleHeight
import PlanarHgas.SimpleHeight

/-!
# Heights for the residue polynomial and its square-free part

A common integer scale `b` makes every root an algebraic integer after
multiplication by `b`. Expand the product of the linear factors `b X - b r`.
Its coefficients are rational algebraic integers. Bounding them before
clearing gives a bound on the exact integer list used by the algorithm.
-/

namespace PlanarHgas.DenseRat

open Polynomial Newton Slp.Emit

theorem scaled_product {ι : Type*} (s : Finset ι) (f : ι → ℂ) {b : ℤ} {t : ℕ}
    (hb : |b| ≤ (2 : ℤ)^t)
    (hf : ∀ j ∈ s, IsIntegral ℤ ((b : ℂ) * f j) ∧ ‖(b : ℂ) * f j‖ ≤ (2 : ℝ)^t)
    (i : ℕ) :
    let x := (∏ j ∈ s, (C (b : ℂ) * X - C ((b : ℂ) * f j))).coeff i
    IsIntegral ℤ x ∧ ‖x‖ ≤ (2 : ℝ)^(s.card * (t+1)) := by
  classical
  have hi : IsIntegral ℤ (b : ℂ) := isIntegral_algebraMap
  have hb' : ‖(b : ℂ)‖ ≤ (2 : ℝ)^t := by
    rw [Complex.norm_intCast]
    exact_mod_cast hb
  dsimp only
  induction s using Finset.induction_on generalizing i with
  | empty =>
    cases i <;> simp [coeff_one, isIntegral_zero, isIntegral_one]
  | @insert j s hj ih =>
    obtain ⟨hj₁,hj₂⟩ := hf j (Finset.mem_insert_self _ _)
    specialize ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    let P := ∏ u ∈ s, (C (b : ℂ) * X - C ((b : ℂ) * f u))
    have hx : IsIntegral ℤ ((X * P).coeff i) ∧
        ‖(X * P).coeff i‖ ≤ (2 : ℝ)^(s.card * (t+1)) := by
      cases i with
      | zero => simp [isIntegral_zero]
      | succ i => rw [coeff_X_mul]; exact ih i
    rw [Finset.prod_insert hj, sub_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_C_mul]
    refine ⟨(hi.mul hx.1).sub (hj₁.mul (ih i).1), ?_⟩
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul, Finset.card_insert_of_notMem hj, Nat.succ_mul, pow_add,
      pow_succ _ t]
    apply (add_le_add (mul_le_mul hb' hx.2 (norm_nonneg _) (by positivity))
      (mul_le_mul hj₂ (ih i).2 (norm_nonneg _) (by positivity))).trans_eq
    ring

theorem scaled_product_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ) (b : ℤ) :
    (∏ j ∈ s, (C (b : ℂ) * X - C ((b : ℂ) * f j))) =
      C ((b : ℂ)^s.card) * ∏ j ∈ s, (X - C (f j)) := by
  simp_rw [map_mul, ← mul_sub]
  rw [Finset.prod_mul_distrib, Finset.prod_const, map_pow]

theorem scaled_coefficient {q : ℚ} {u : ℤ} {t : ℕ} (hu : u ≠ 0)
    (hb : |u| ≤ (2 : ℤ)^t) (hi : IsIntegral ℤ ((u : ℂ) * (q : ℂ)))
    (hm : ‖(u : ℂ) * (q : ℂ)‖ ≤ (2 : ℝ)^t) :
    |q.num| ≤ (2 : ℤ)^t ∧ q.den ≤ 2^t := by
  have he : ((u * q : ℚ) : ℂ) = (u : ℂ) * (q : ℂ) := by push_cast; rfl
  obtain ⟨m, hm'⟩ := integer_of_integral_rat (he.symm ▸ hi : IsIntegral ℤ ((u * q : ℚ) : ℂ))
  have h : (m : ℚ) = (u : ℚ) * q := by exact_mod_cast hm'
  rw [← he, ← hm', Complex.norm_intCast] at hm
  have ht : |m| ≤ (2 : ℤ)^t := by exact_mod_cast hm
  have hq : q = (m : ℚ) / u := by
    rw [h, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hu)]
  obtain ⟨v, hn, hd⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den m hu
  rw [← hq] at hn hd
  have hv := Int.one_le_abs (left_ne_zero_of_mul (hd ▸ hu : v * q.den ≠ 0))
  constructor
  · apply (le_mul_of_one_le_left (abs_nonneg _) hv).trans
    rw [← abs_mul, ← hn]
    exact ht
  · have hden : (q.den : ℤ) ≤ (2 : ℤ)^t := by
      apply (le_mul_of_one_le_left (by positivity) hv).trans
      rw [← Int.abs_natCast, ← abs_mul, ← hd]
      exact hb
    exact_mod_cast hden

/-- Bits for a rational numerator or denominator before clearing. -/
def residueSlotBits (n τ : ℕ) := n^2 * (differenceBits n τ + 1)

/-- Bit budget for one integer slot after clearing all denominators. -/
def residueBits (n τ : ℕ) :=
  let t := residueSlotBits n τ
  t + (n^2 + 1) * t + 1

theorem residueBits_mono {m n u v : ℕ} (hm : m ≤ n) (hu : u ≤ v) :
    residueBits m u ≤ residueBits n v := by
  unfold residueBits residueSlotBits differenceBits
  dsimp only
  gcongr

variable {a d : List ℤ} {τ : ℕ}

theorem residueMonic_slots (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    (ca : ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^τ)
    (cd : ∀ i, |(intPoly d).coeff i| ≤ (2 : ℤ)^τ) :
    let n := (intPoly d).natDegree
    SlotBounds (residueMonic a d) (n^2 + 1) (residueSlotBits n τ) (residueSlotBits n τ) := by
  let A := intPoly a
  let D := intPoly d
  let n := D.natDegree
  let t := differenceBits n τ
  let s := poles D ×ˢ poles D
  let f := fun u : ℂ × ℂ => (residue A D u.1 - residue A D u.2) / (2 * Complex.I)
  have hc : s.card = n^2 := by rw [Finset.card_product, poles_card hs, sq]
  obtain ⟨b, hb, hb', hf⟩ := difference_scale hs hv.1 ca cd
  have hprod (i : ℕ) := scaled_product s f hb' (fun u hu =>
    hf _ (Finset.mem_product.mp hu).1 _ (Finset.mem_product.mp hu).2) i
  have he : (∏ u ∈ s, (X - C (f u))) =
      (poly (residueMonic a d)).map (algebraMap ℝ ℂ) := by
    rw [residueMonic_spec a d hs, Finset.prod_product]
    rfl
  have hu : |b ^ (n^2)| ≤ (2 : ℤ)^residueSlotBits n τ := by
    rw [abs_pow, residueSlotBits, pow_mul']
    exact pow_le_pow_left₀ (abs_nonneg _) (hb'.trans
      (pow_le_pow_right₀ (by decide) (Nat.le_succ t))) _
  intro _ i
  have h := hprod i
  dsimp only at h
  rw [scaled_product_eq, hc, he, coeff_C_mul, coeff_map, coeff_poly,
    ← Int.cast_pow, map_ratCast] at h
  obtain ⟨hn, hd⟩ := scaled_coefficient (pow_ne_zero _ hb) hu h.1 h.2
  refine ⟨hn, hd, fun hi => ?_⟩
  rw [List.getElem?_eq_none (by simp only [residueMonic, vietaList_length, deg_asRat]; exact hi)]
  rfl

theorem residueList_bits (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    (ca : ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^τ)
    (cd : ∀ i, |(intPoly d).coeff i| ≤ (2 : ℤ)^τ) :
    bits (residueList a d) ≤ residueBits (intPoly d).natDegree τ := by
  have h := residueMonic_slots hv hs ca cd
  exact h.clear_bits h.common_le

/-- Bound the polynomial used to isolate labels after removing repeated roots. -/
theorem simpleList_residueList_bits (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    (ca : ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^τ)
    (cd : ∀ i, |(intPoly d).coeff i| ≤ (2 : ℤ)^τ) :
    let n := (intPoly d).natDegree
    bits (simpleList (residueList a d)) ≤ simpleBits (n^2) (residueBits n τ) := by
  obtain ⟨hn, he, _⟩ := residueList_spec a d hs
  exact (simpleList_bits hn (bits_bound _)).trans
    (simpleBits_mono he.le (residueList_bits hv hs ca cd))

/-- Total coefficient-list sizes in terms of the two input lengths in bits. -/
theorem residueList_listBits (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable) :
    let L := listBits d + listBits a
    listBits (residueList a d) ≤ (L^2 + 1) * (residueBits L L + 1) ∧
    listBits (simpleList (residueList a d)) ≤
      (L^2 + 1) * (simpleBits (L^2) (residueBits L L) + 1) := by
  intro L
  have hd : (intPoly d).natDegree ≤ L := by
    rw [← Slp.Emit.degree_eq]
    exact (degree_le_length d).trans ((listBits_bounds d).1.trans (Nat.le_add_right _ _))
  have bound (xs : List ℤ) (h : listBits xs ≤ L) (i : ℕ) :
      |(intPoly xs).coeff i| ≤ (2 : ℤ)^L :=
    (bits_bound xs i).trans (pow_le_pow_right₀ (by decide) ((listBits_bounds xs).2.trans h))
  have ca := bound a (Nat.le_add_left _ _)
  have cd := bound d (Nat.le_add_right _ _)
  have hsq := Nat.pow_le_pow_left hd 2
  have hR := residueBits_mono hd (le_refl L)
  constructor
  · refine (listBits_le_length_mul _).trans (Nat.mul_le_mul ?_ ?_)
    · rw [residueList_length]
      exact Nat.add_le_add_right hsq _
    · exact Nat.add_le_add_right ((residueList_bits hv hs ca cd).trans hR) _
  · refine (listBits_le_length_mul _).trans (Nat.mul_le_mul ?_ ?_)
    · apply (simpleList_length _).trans
      rw [(residueList_spec a d hs).2.1]
      exact Nat.add_le_add_right hsq _
    · exact Nat.add_le_add_right ((simpleList_residueList_bits hv hs ca cd).trans
        (simpleBits_mono hsq hR)) _

/-- The exponent used by the label isolation test is polynomially bounded. -/
theorem sepBits_le (ha : intPoly a ≠ 0) (ca : ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^τ) :
    let n := (intPoly a).natDegree
    sepBits a ≤ n * (simpleBits n τ + 2 * n) := by
  intro n
  rw [sepBits, deg_asRat]
  apply (sigma0_bound _ _).trans
  have hd : (intPoly (simpleList a)).natDegree ≤ n := simpleList_degree a
  have hb := simpleList_bits ha ca
  exact Nat.mul_le_mul hd (Nat.add_le_add hb (Nat.mul_le_mul_left _ hd))

end PlanarHgas.DenseRat
