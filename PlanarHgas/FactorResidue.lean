import PlanarHgas.Factorization
import PlanarHgas.Residue

/-! The top coefficient of the upper numerator determines the real integral.

Regrouping a partial fraction expansion by half-plane gives polynomial
numerators by clearing just the corresponding factor. Uniqueness identifies
the upper numerator with the one from the factorisation certificate. -/

namespace PlanarHgas

open Polynomial MeasureTheory

noncomputable section

/-- Cancel the denominator of a single term of order `j+1`. -/
private def poleQuotient (U : ℂ[X]) (z : ℂ) (j : ℕ) : ℂ[X] :=
  U /ₘ (X - C z) ^ (j + 1)

private theorem poleQuotient_mul {U : ℂ[X]} {z : ℂ} {j : ℕ}
    (hj : j < U.rootMultiplicity z) :
    (X - C z) ^ (j + 1) * poleQuotient U z j = U := by
  have hd : (X - C z) ^ (j + 1) ∣ U :=
    (pow_dvd_pow _ hj).trans (pow_rootMultiplicity_dvd U z)
  have he := modByMonic_add_div U ((X - C z) ^ (j + 1))
  rwa [(modByMonic_eq_zero_iff_dvd ((monic_X_sub_C z).pow _)).mpr hd, zero_add] at he

private theorem poleQuotient_monic {U : ℂ[X]} (hU : U.Monic) {z : ℂ} {j : ℕ}
    (hj : j < U.rootMultiplicity z) : (poleQuotient U z j).Monic :=
  Monic.of_mul_monic_left ((monic_X_sub_C z).pow (j + 1)) (by
    rw [poleQuotient_mul hj]
    exact hU)

private theorem poleQuotient_degree (U : ℂ[X]) (z : ℂ) (j : ℕ) :
    (poleQuotient U z j).natDegree = U.natDegree - (j + 1) := by
  rw [poleQuotient, natDegree_divByMonic _ ((monic_X_sub_C z).pow _),
    natDegree_pow, natDegree_X_sub_C, mul_one]

private def grouped (U : ℂ[X]) (s : Finset ℂ) (n : ℂ → ℕ) (c : ℂ → ℕ → ℂ) : ℂ[X] :=
  ∑ z ∈ s, ∑ j ∈ Finset.range (n z), C (c z j) * poleQuotient U z j

private theorem grouped_degree (U : ℂ[X]) (s : Finset ℂ) (n : ℂ → ℕ) (c : ℂ → ℕ → ℂ) :
    (grouped U s n c).natDegree ≤ U.natDegree - 1 := by
  unfold grouped
  apply natDegree_sum_le_of_forall_le
  intro z hz
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [poleQuotient_degree]
  omega

private theorem grouped_top {U : ℂ[X]} {s : Finset ℂ} {n : ℂ → ℕ}
    (hU : U.Monic) (hn : ∀ z ∈ s, 0 < n z) (hm : ∀ z ∈ s, n z = U.rootMultiplicity z)
    (c : ℂ → ℕ → ℂ) : (grouped U s n c).coeff (U.natDegree - 1) = ∑ z ∈ s, c z 0 := by
  rw [grouped, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro z hz
  have hpos := hn z hz
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hpos)]
  · rw [hm z hz] at hpos
    rw [coeff_C_mul, ← poleQuotient_degree U z 0,
      (poleQuotient_monic hU hpos).coeff_natDegree, mul_one]
  · intro j hj hj0
    have hj' := Finset.mem_range.mp hj
    rw [hm z hz] at hj'
    have hmul := congrArg natDegree (poleQuotient_mul hj')
    rw [natDegree_mul ((monic_X_sub_C z).pow _).ne_zero
      (poleQuotient_monic hU hj').ne_zero, natDegree_pow, natDegree_X_sub_C] at hmul
    apply coeff_eq_zero_of_natDegree_lt
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)

private theorem grouped_eval {U : ℂ[X]} {s : Finset ℂ} {n : ℂ → ℕ}
    (hm : ∀ z ∈ s, n z = U.rootMultiplicity z) (c : ℂ → ℕ → ℂ) {t : ℂ}
    (ht : U.eval t ≠ 0) : (grouped U s n c).eval t / U.eval t =
      ∑ z ∈ s, ∑ j ∈ Finset.range (n z), c z j / (t - z) ^ (j + 1) := by
  rw [div_eq_iff ht, grouped, eval_finsetSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  rw [eval_finsetSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [hm z hz] at hj'
  have hmul := congrArg (fun p : ℂ[X] => p.eval t) (poleQuotient_mul hj')
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hmul
  have hne : (t - z) ^ (j + 1) ≠ 0 := left_ne_zero_of_mul (hmul ▸ ht)
  rw [eval_mul, eval_C, ← hmul, ← mul_assoc, div_mul_cancel₀ _ hne]

/-- The sum of simple-pole coefficients in the upper half-plane is the top
coefficient of `W`. This holds for any expansion of `A / B` with the indicated
multiplicities, including when some of its coefficients vanish. -/
theorem factor_top_residue {A B U W : ℂ[X]} {l : ℂ} {c : ℂ → ℕ → ℂ}
    (hl : l ≠ 0) (hU : U.Monic) (hu : ∀ z ∈ U.roots, 0 < z.im)
    (hw : W.natDegree < U.natDegree)
    (hB : B = C l * (U * coeffConj U))
    (hA : A = C l * (W * coeffConj U + coeffConj W * U))
    (he : ∀ t : ℂ, B.eval t ≠ 0 → A.eval t / B.eval t =
      ∑ z ∈ B.roots.toFinset, ∑ j ∈ Finset.range (B.rootMultiplicity z),
        c z j / (t - z) ^ (j + 1)) :
    W.coeff (U.natDegree - 1) = ∑ z ∈ B.roots.toFinset with 0 < z.im, c z 0 := by
  classical
  let V := coeffConj U
  let s := B.roots.toFinset
  let n := fun z => B.rootMultiplicity z
  let up := fun z : ℂ => 0 < z.im
  let s₁ := s.filter up
  let s₂ := s.filter (fun z => ¬up z)
  have hV : V.Monic := hU.map _
  have hUV : U * V ≠ 0 := mul_ne_zero hU.ne_zero hV.ne_zero
  have hB0 : B ≠ 0 := hB.symm ▸ mul_ne_zero (C_ne_zero.mpr hl) hUV
  have hn (z : ℂ) (hz : z ∈ s) : 0 < n z :=
    (rootMultiplicity_pos hB0).mpr ((mem_roots hB0).mp (Multiset.mem_toFinset.mp hz))
  have hmul (z : ℂ) : n z = U.rootMultiplicity z + V.rootMultiplicity z := by
    have hc : (C l).rootMultiplicity z = 0 :=
      rootMultiplicity_eq_zero (by rw [IsRoot.def, eval_C]; exact hl)
    change B.rootMultiplicity z = _
    rw [hB, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hl) hUV), hc,
      zero_add, rootMultiplicity_mul hUV]
  have h₁ (z : ℂ) (hz : z ∈ s₁) : n z = U.rootMultiplicity z := by
    have hp := (Finset.mem_filter.mp hz).2
    rw [hmul, rootMultiplicity_eq_zero (p := V) (x := z), add_zero]
    intro h
    exact (coeffConj_lower hu z ((mem_roots hV.ne_zero).mpr h)).not_ge hp.le
  have h₂ (z : ℂ) (hz : z ∈ s₂) : n z = V.rootMultiplicity z := by
    have hp := (Finset.mem_filter.mp hz).2
    rw [hmul, rootMultiplicity_eq_zero (p := U) (x := z), zero_add]
    intro h
    exact hp (hu z ((mem_roots hU.ne_zero).mpr h))
  let W₁ := grouped U s₁ n c
  let W₂ := grouped V s₂ n c
  have hnum : W * V + coeffConj W * U = W₁ * V + W₂ * U := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine s.finite_toSet.infinite_compl.mono ?_
    intro t ht
    have htB : B.eval t ≠ 0 := fun h =>
      ht (Multiset.mem_toFinset.mpr ((mem_roots hB0).mpr h))
    have htB' : l * (U.eval t * V.eval t) ≠ 0 := by
      rw [hB, eval_mul, eval_C, eval_mul] at htB
      exact htB
    have htU := left_ne_zero_of_mul (right_ne_zero_of_mul htB')
    have htV := right_ne_zero_of_mul (right_ne_zero_of_mul htB')
    have hpart : A.eval t / B.eval t = W₁.eval t / U.eval t + W₂.eval t / V.eval t := by
      rw [he t htB]
      unfold W₁ W₂
      rw [grouped_eval h₁ c htU, grouped_eval h₂ c htV]
      exact (Finset.sum_filter_add_sum_filter_not s up _).symm
    rw [hA, hB, eval_mul, eval_mul (p := C l), eval_C, eval_mul (p := U)] at hpart
    change l * (W * V + coeffConj W * U).eval t / (l * (U.eval t * V.eval t)) = _ at hpart
    change (W * V + coeffConj W * U).eval t = (W₁ * V + W₂ * U).eval t
    rw [mul_div_mul_left _ _ hl, div_add_div _ _ htU htV, div_left_inj' (mul_ne_zero htU htV)] at hpart
    rw [hpart, eval_add, eval_mul, eval_mul, mul_comm (U.eval t)]
  have hw₁ : W₁.natDegree < U.natDegree :=
    (grouped_degree U s₁ n c).trans_lt (by omega)
  have hEq := factor_left_unique (upper_factor_coprime hU hu) hw hw₁ hnum
  rw [hEq]
  exact grouped_top hU (fun z hz => hn z (Finset.mem_filter.mp hz).1) h₁ c

/-- A nonzero leading coefficient and the upper-root condition already
exclude real zeros in any solution of the certificate equations. -/
theorem factor_no_real_zeros {D : ℝ[X]} {U : ℂ[X]} (hl : D.leadingCoeff ≠ 0)
    (hU : U.Monic) (hu : ∀ z ∈ U.roots, 0 < z.im)
    (hD : D.map Complex.ofRealHom = C (D.leadingCoeff : ℂ) * (U * coeffConj U)) :
    ∀ t : ℝ, D.eval t ≠ 0 := by
  intro t ht
  have htU : U.eval (t : ℂ) ≠ 0 := fun h => (lt_irrefl (0 : ℝ))
    (hu t ((mem_roots hU.ne_zero).mpr h))
  have hc : (coeffConj U).Monic := hU.map _
  have htV : (coeffConj U).eval (t : ℂ) ≠ 0 := fun h => (lt_irrefl (0 : ℝ))
    (coeffConj_lower hu t ((mem_roots hc.ne_zero).mpr h))
  have he : (D.map Complex.ofRealHom).eval (Complex.ofRealHom t) = 0 := by
    rw [eval_map, eval₂_at_apply, ht, map_zero]
  rw [hD, eval_mul, eval_C, eval_mul] at he
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hl) (mul_ne_zero htU htV) he

/-- The integral of the real rational function is determined by the certificate. -/
theorem factor_integral {A D : ℝ[X]} {U W : ℂ[X]} {m : ℕ}
    (hdeg : D.natDegree = 2 * m) (ha : A.natDegree ≤ 2 * m - 2)
    (hU : U.Monic) (hdu : U.natDegree = m) (hu : ∀ z ∈ U.roots, 0 < z.im)
    (hw : W.natDegree < m)
    (hD : D.map Complex.ofRealHom = C (D.leadingCoeff : ℂ) * (U * coeffConj U))
    (hA : A.map Complex.ofRealHom =
      C (D.leadingCoeff : ℂ) * (W * coeffConj U + coeffConj W * U)) :
    (∫ t : ℝ, A.eval t / D.eval t) = -2 * Real.pi * (W.coeff (m - 1)).im := by
  have hl : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro e
    rw [e, natDegree_zero] at hdeg
    omega)
  have hne := factor_no_real_zeros hl hU hu hD
  obtain ⟨c, _, he, _, _, hint⟩ :=
    residue_formula (A := A) (Or.inr (by omega)) hne
  have htop := factor_top_residue (c := c) (Complex.ofReal_ne_zero.mpr hl) hU hu
    (show W.natDegree < U.natDegree by omega) hD hA he
  rw [hdu] at htop
  rw [htop]
  exact hint

/-- Sign test in the orientation used by the tangent chart. -/
theorem factor_integral_sign {A D : ℝ[X]} {U W : ℂ[X]} {m : ℕ}
    (hdeg : D.natDegree = 2 * m) (ha : A.natDegree ≤ 2 * m - 2)
    (hU : U.Monic) (hdu : U.natDegree = m) (hu : ∀ z ∈ U.roots, 0 < z.im)
    (hw : W.natDegree < m)
    (hD : D.map Complex.ofRealHom = C (D.leadingCoeff : ℂ) * (U * coeffConj U))
    (hA : A.map Complex.ofRealHom =
      C (D.leadingCoeff : ℂ) * (W * coeffConj U + coeffConj W * U)) (σ : ℝ) :
    0 < (∫ t : ℝ, (-σ * A.eval t) / D.eval t) ↔ 0 < σ * (W.coeff (m - 1)).im := by
  simp_rw [mul_div_assoc (-σ)]
  rw [integral_const_mul, factor_integral hdeg ha hU hdu hu hw hD hA]
  have hp : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  rw [show -σ * (-2 * Real.pi * (W.coeff (m - 1)).im) =
    (2 * Real.pi) * (σ * (W.coeff (m - 1)).im) by ring, mul_pos_iff_of_pos_left hp]

end

end PlanarHgas
