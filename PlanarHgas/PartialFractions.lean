import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.BigOperators.Fin

/-! Partial fractions at repeated poles over an arbitrary splitting field.

After clearing denominators, terms with a simple pole have degree N−1, where N
is the degree of the denominator. Their coefficients sum to zero when the
numerator has degree at most N−2. This argument works over finite fields too. -/

namespace PlanarHgas

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

private def poleProduct (s : Finset K) (m : K → ℕ) : K[X] :=
  ∏ z ∈ s, (X - C z) ^ m z

private theorem poleProduct_monic (s : Finset K) (m : K → ℕ) :
    (poleProduct s m).Monic :=
  monic_prod_of_monic _ _ fun z _ => (monic_X_sub_C z).pow _

private theorem linear_remainder {z : K} {p : K[X]} (h : p.degree < (X - C z).degree) :
    p = C (p.coeff 0) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [degree_X_sub_C] at h
  have hn : p.natDegree < 1 := (natDegree_lt_iff_degree_lt hp).mpr (by simpa using h)
  exact eq_C_of_natDegree_eq_zero (by omega)

variable [DecidableEq K] {s : Finset K} {m : K → ℕ}

-- The cofactor left after cancelling a pole of order j+1.
private def poleCofactor (s : Finset K) (m : K → ℕ) (z : K) (j : ℕ) : K[X] :=
  (X - C z) ^ (m z - (j + 1)) * poleProduct (s.erase z) m

private theorem poleCofactor_monic (s : Finset K) (m : K → ℕ) (z : K) (j : ℕ) :
    (poleCofactor s m z j).Monic :=
  ((monic_X_sub_C z).pow _).mul (poleProduct_monic _ _)

private theorem poleCofactor_mul {z : K} {j : ℕ} (hz : z ∈ s) (hj : j < m z) :
    (X - C z) ^ (j + 1) * poleCofactor s m z j = poleProduct s m := by
  rw [poleCofactor, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
  exact Finset.mul_prod_erase s (fun w => (X - C w) ^ m w) hz

private theorem poleCofactor_degree {z : K} {j : ℕ} (hz : z ∈ s) (hj : j < m z) :
    (j + 1) + (poleCofactor s m z j).natDegree = (poleProduct s m).natDegree := by
  rw [← poleCofactor_mul hz hj, natDegree_mul ((monic_X_sub_C z).pow _).ne_zero
    (poleCofactor_monic _ _ _ _).ne_zero, natDegree_pow, natDegree_X_sub_C, mul_one]

private def cleared (s : Finset K) (m : K → ℕ) (c : K → ℕ → K) : K[X] :=
  ∑ z ∈ s, ∑ j ∈ Finset.range (m z), C (c z j) * poleCofactor s m z j

-- The division theorem indexes each remainder by the power left in the numerator.
-- Reversing the indices gives increasing pole orders in the denominator.
private theorem cleared_decomposition (F : K[X]) (s : Finset K) (m : K → ℕ) :
    ∃ (q : K[X]) (c : K → ℕ → K), F = q * poleProduct s m + cleared s m c := by
  obtain ⟨q, r, hr, hF⟩ := eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow (s := s)
    (g := fun z => X - C z) F (fun z _ => monic_X_sub_C z)
    (fun _ _ _ _ h => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit) m
  let c := fun (z : K) (j : ℕ) =>
    if hj : j < m z then (r z (Fin.rev ⟨j, hj⟩)).coeff 0 else 0
  refine ⟨q, c, hF.trans (congrArg (q * poleProduct s m + ·) ?_)⟩
  unfold cleared
  apply Finset.sum_congr rfl
  intro z hz
  rw [← Equiv.sum_comp Fin.revPerm, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.revPerm_apply, linear_remainder (hr z hz j.rev), Fin.val_rev, mul_assoc]
  simp only [c, dif_pos j.isLt, poleCofactor, poleProduct]

private theorem cleared_degree (s : Finset K) (m : K → ℕ) (c : K → ℕ → K) :
    (cleared s m c).natDegree ≤ (poleProduct s m).natDegree - 1 := by
  unfold cleared
  apply natDegree_sum_le_of_forall_le
  intro z hz
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hdeg := poleCofactor_degree hz (Finset.mem_range.mp hj)
  exact (natDegree_C_mul_le _ _).trans (by omega)

-- Only j = 0 contributes to the coefficient one degree below the denominator.
private theorem cleared_top (hm : ∀ z ∈ s, 0 < m z) (c : K → ℕ → K) :
    (cleared s m c).coeff ((poleProduct s m).natDegree - 1) = ∑ z ∈ s, c z 0 := by
  rw [cleared, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro z hz
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (hm z hz))]
  · have hdeg := poleCofactor_degree hz (hm z hz)
    have he : (poleProduct s m).natDegree - 1 = (poleCofactor s m z 0).natDegree := by omega
    rw [coeff_C_mul, he, (poleCofactor_monic _ _ _ _).coeff_natDegree, mul_one]
  · intro j hj hj0
    have hdeg := poleCofactor_degree hz (Finset.mem_range.mp hj)
    apply coeff_eq_zero_of_natDegree_lt
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)

private theorem proper_cleared (F : K[X]) (hm : ∀ z ∈ s, 0 < m z)
    (h : F.natDegree + 2 ≤ (poleProduct s m).natDegree) :
    ∃ c : K → ℕ → K, (∑ z ∈ s, c z 0) = 0 ∧ F = cleared s m c := by
  obtain ⟨q, c, hF⟩ := cleared_decomposition F s m
  have hq : q = 0 := by
    by_contra hq
    have hprod := natDegree_mul hq (poleProduct_monic s m).ne_zero
    have hrem := cleared_degree s m c
    have hlt : (cleared s m c).natDegree < (q * poleProduct s m).natDegree := by omega
    rw [hF, natDegree_add_eq_left_of_natDegree_lt hlt] at h
    omega
  rw [hq, zero_mul, zero_add] at hF
  refine ⟨c, ?_, hF⟩
  rw [← cleared_top hm c, ← hF]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem eval_cleared {L : Type*} [Field L] (φ : K →+* L)
    (c : K → ℕ → K) {t : L} (ht : (poleProduct s m).eval₂ φ t ≠ 0) :
    (cleared s m c).eval₂ φ t / (poleProduct s m).eval₂ φ t =
      ∑ z ∈ s, ∑ j ∈ Finset.range (m z), φ (c z j) / (t - φ z) ^ (j + 1) := by
  rw [div_eq_iff ht, cleared, eval₂_finsetSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  rw [eval₂_finsetSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hmul := congrArg (fun p : K[X] => p.eval₂ φ t)
    (poleCofactor_mul hz (Finset.mem_range.mp hj))
  simp only [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C] at hmul
  have hne : (t - φ z) ^ (j + 1) ≠ 0 := left_ne_zero_of_mul (hmul ▸ ht)
  rw [eval₂_mul, eval₂_C, ← hmul, ← mul_assoc, div_mul_cancel₀ _ hne]

/-- Choose coefficients in the splitting field K and evaluate in any extension L. -/
theorem proper_fractions_map {L : Type*} [Field L] (φ : K →+* L)
    {A D : K[X]} (hs : D.Splits) (hd : D ≠ 0)
    (h : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree) :
    ∃ c : K → ℕ → K, (∑ z ∈ D.roots.toFinset, c z 0) = 0 ∧
      ∀ t : L, D.eval₂ φ t ≠ 0 → A.eval₂ φ t / D.eval₂ φ t =
        ∑ z ∈ D.roots.toFinset, ∑ j ∈ Finset.range (D.rootMultiplicity z),
          φ (c z j) / (t - φ z) ^ (j + 1) := by
  rcases h with rfl | h
  · exact ⟨fun _ _ => 0, by simp, by simp⟩
  let s := D.roots.toFinset
  let m := fun z => D.rootMultiplicity z
  have hm (z : K) (hz : z ∈ s) : 0 < m z :=
    (rootMultiplicity_pos hd).mpr ((mem_roots hd).mp (Multiset.mem_toFinset.mp hz))
  -- Normalize the numerator and denominator by the same leading coefficient.
  have hD : D = C D.leadingCoeff * poleProduct s m :=
    hs.eq_prod_roots.trans (congrArg (C D.leadingCoeff * ·) prod_multiset_root_eq_finset_root)
  have hdeg : D.natDegree = (poleProduct s m).natDegree :=
    (congrArg natDegree hD).trans (natDegree_C_mul (leadingCoeff_ne_zero.mpr hd))
  let F := C D.leadingCoeff⁻¹ * A
  have hF : F.natDegree + 2 ≤ (poleProduct s m).natDegree := by
    have hle : F.natDegree ≤ A.natDegree := natDegree_C_mul_le _ _
    omega
  obtain ⟨c, hzero, heq⟩ := proper_cleared F hm hF
  refine ⟨c, hzero, ?_⟩
  intro t ht
  have hDt : D.eval₂ φ t = φ D.leadingCoeff * (poleProduct s m).eval₂ φ t := by
    exact (congrArg (fun p : K[X] => p.eval₂ φ t) hD).trans (by rw [eval₂_mul, eval₂_C])
  have hp : (poleProduct s m).eval₂ φ t ≠ 0 := right_ne_zero_of_mul (hDt ▸ ht)
  calc
    A.eval₂ φ t / D.eval₂ φ t = F.eval₂ φ t / (poleProduct s m).eval₂ φ t := by
      unfold F
      rw [hDt, eval₂_mul, eval₂_C, map_inv₀, div_mul_eq_div_div, div_eq_inv_mul _ (φ D.leadingCoeff)]
    _ = _ := by rw [heq]; exact eval_cleared φ c hp

/-- The partial fraction expansion with repeated poles. The index j = 0 gives
the residue. A degree gap of two forces their sum to vanish. -/
theorem proper_fractions {A D : K[X]} (hs : D.Splits) (hd : D ≠ 0)
    (h : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree) :
    ∃ c : K → ℕ → K, (∑ z ∈ D.roots.toFinset, c z 0) = 0 ∧
      ∀ t : K, D.eval t ≠ 0 → A.eval t / D.eval t =
        ∑ z ∈ D.roots.toFinset, ∑ j ∈ Finset.range (D.rootMultiplicity z),
          c z j / (t - z) ^ (j + 1) := by
  simpa only [eval₂_id, RingHom.id_apply] using proper_fractions_map (RingHom.id K) hs hd h

end

end PlanarHgas
