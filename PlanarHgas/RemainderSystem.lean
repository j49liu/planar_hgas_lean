import PlanarHgas.RemainderFrame
import PlanarHgas.FactorHeightSystem
import PlanarHgas.RatSize

/-!
# A bounded linear system for normalized remainders

Normalize the cofactor `T` to be monic. Its lower coefficients and the
coefficients of the similarly scaled remainder `Q` are part of the unique
solution of a linear system over the integers. The entries are shifted
input coefficients, zeros and units.
-/

namespace PlanarHgas.Remainder

open Polynomial Finset FactorHeight Subdivision

noncomputable section

variable {n t d b : ℕ} {A B : ℤ[X]} {P Q U T : ℚ[X]}
local notation "ℚ₀" => algebraMap ℤ ℚ
local notation "ι" => Fin (n+n+1) ⊕ Fin t ⊕ Fin d

private def col (A B : ℤ[X]) : ι → ℤ[X]
  | .inl i => X ^ i.val * A
  | .inr (.inl i) => X ^ i.val * B
  | .inr (.inr i) => -(X ^ i.val)

private theorem sum_cols (x : ι → ℚ) :
    let s := pack (fun i => x (.inl i))
    let y := pack (fun i => x (.inr (.inl i)))
    let z := pack (fun i => x (.inr (.inr i)))
    (∑ i, C (x i) * (col A B i).map ℚ₀) = s * A.map ℚ₀ + y * B.map ℚ₀ - z := by
  dsimp only
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [col, pack, Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_neg,
    sum_mul, mul_assoc, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc]

private theorem system_eq (x : ι → ℚ) (v : ℤ[X]) :
    let s := pack (fun i => x (.inl i))
    let y := pack (fun i => x (.inr (.inl i)))
    let z := pack (fun i => x (.inr (.inr i)))
    (∀ k, ∑ i, ((col A B i).coeff k : ℚ) * x i = (v.coeff k : ℚ)) ↔
      s * A.map ℚ₀ + y * B.map ℚ₀ - z = v.map ℚ₀ := by
  dsimp only
  rw [← sum_cols x, Polynomial.ext_iff]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_map, mul_comm (x _)]
  rfl

private theorem col_bound (ha : ∀ i, |A.coeff i| ≤ (2:ℤ)^b)
    (hb : ∀ i, |B.coeff i| ≤ (2:ℤ)^b) (k : ℕ) (i : ι) :
    |(col A B i).coeff k| ≤ (2:ℤ)^b := by
  rcases i with i | i | i
  · rw [col, coeff_X_pow_mul']
    split
    · exact ha _
    · rw [abs_zero]; positivity
  · rw [col, coeff_X_pow_mul']
    split
    · exact hb _
    · rw [abs_zero]; positivity
  · rw [col, coeff_neg, abs_neg, coeff_X_pow]
    split
    · rw [abs_one]; exact one_le_pow₀ (by decide)
    · rw [abs_zero]; positivity

variable (h : Frame (A.map ℚ₀) (B.map ℚ₀) P Q U T)

include h

private theorem system_kernel
    (x : (Fin (n+n+1) ⊕ Fin T.natDegree ⊕ Fin P.natDegree) → ℚ)
    (hx : ∀ k, ∑ i, ((col A B i).coeff k : ℚ) * x i = 0) : x = 0 := by
  let s := pack (fun i => x (.inl i))
  let y := pack (fun i => x (.inr (.inl i)))
  let z := pack (fun i => x (.inr (.inr i)))
  have he : s * A.map ℚ₀ + y * B.map ℚ₀ - z = 0 := by
    simpa only [Polynomial.map_zero] using
      (system_eq (A := A) (B := B) x 0).mp (by simpa using hx)
  have hy : y.degree < T.degree := by rw [degree_eq_natDegree h.pivot]; exact degree_pack _
  have hz : z.degree < P.degree := by rw [degree_eq_natDegree h.first]; exact degree_pack _
  have hdiv : A.map ℚ₀ ∣ z - y * B.map ℚ₀ := ⟨s, by linear_combination -he⟩
  obtain ⟨hy',hz'⟩ := h.unique_low hy hz hdiv
  rw [hy',hz',zero_mul,add_zero,sub_zero] at he
  have hs := (mul_eq_zero.mp he).resolve_right h.input
  funext i
  rcases i with j | j | j
  · exact coeff_of_pack_zero hs j
  · exact coeff_of_pack_zero hy' j
  · exact coeff_of_pack_zero hz' j

private theorem normalized_system (ha : A.natDegree ≤ n) (hb : B.natDegree ≤ n)
    (hlt : Q.degree < P.degree) :
    ∃ S : ℚ[X], S.degree < ↑(n+n+1) ∧
      S * A.map ℚ₀ + (C T.leadingCoeff⁻¹*T - X^T.natDegree) * B.map ℚ₀ -
        C T.leadingCoeff⁻¹*Q = -(X^T.natDegree * B.map ℚ₀) := by
  obtain ⟨s, hs⟩ := h.right
  have hn : T.natDegree + P.natDegree ≤ n := h.balance.trans_le (natDegree_map_le.trans ha)
  have he : (Q - T*B.map ℚ₀).natDegree ≤ n+n := by
    apply (natDegree_sub_le _ _).trans
    have hq := natDegree_le_natDegree hlt.le
    have hB : (B.map ℚ₀).natDegree ≤ n := natDegree_map_le.trans hb
    exact max_le (by omega) (natDegree_mul_le.trans (by omega))
  have hs' : s.natDegree ≤ n+n := by
    by_cases hz : s = 0
    · simp [hz]
    rw [hs, natDegree_mul h.input hz] at he
    omega
  refine ⟨C T.leadingCoeff⁻¹ * s, ?_, ?_⟩
  · exact (natDegree_le_iff_degree_le.mp ((natDegree_C_mul_le _ _).trans hs')).trans_lt
      (by exact_mod_cast Nat.lt_succ_self (n+n))
  · linear_combination -(C T.leadingCoeff⁻¹) * hs

private theorem system_solution (ha : A.natDegree ≤ n) (hb : B.natDegree ≤ n)
    (hlt : Q.degree < P.degree) :
    ∃ x : (Fin (n+n+1) ⊕ Fin T.natDegree ⊕ Fin P.natDegree) → ℚ,
      (∀ k, ∑ i, ((col A B i).coeff k : ℚ) * x i =
        ((-(X^T.natDegree * B)).coeff k : ℚ)) ∧
      ∀ i : Fin P.natDegree, x (.inr (.inr i)) = (C T.leadingCoeff⁻¹*Q).coeff i.val := by
  obtain ⟨s, hs, he⟩ := normalized_system h ha hb hlt
  let y := C T.leadingCoeff⁻¹*T - X^T.natDegree
  let z := C T.leadingCoeff⁻¹*Q
  have ht := leadingCoeff_ne_zero.mpr h.pivot
  have hy : y.degree < ↑T.natDegree := by
    have hd : (C T.leadingCoeff⁻¹*T).degree = ↑T.natDegree := by
      rw [degree_C_mul (inv_ne_zero ht), degree_eq_natDegree h.pivot]
    rw [← hd]
    exact degree_sub_lt (by rw [hd, degree_X_pow])
      (mul_ne_zero (C_ne_zero.mpr (inv_ne_zero ht)) h.pivot)
      (by rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ ht, leadingCoeff_X_pow])
  have hz : z.degree < ↑P.natDegree := by
    rw [show z = C T.leadingCoeff⁻¹*Q from rfl, degree_C_mul (inv_ne_zero ht),
      ← degree_eq_natDegree h.first]
    exact hlt
  let x : (Fin (n+n+1) ⊕ Fin T.natDegree ⊕ Fin P.natDegree) → ℚ :=
    Sum.elim (fun i => s.coeff i.val) (Sum.elim (fun i => y.coeff i.val) (fun i => z.coeff i.val))
  refine ⟨x, (system_eq x _).mpr ?_, fun _ => rfl⟩
  simp only [x, Sum.elim_inl, Sum.elim_inr, pack_coeff hs, pack_coeff hy, pack_coeff hz,
    Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow, map_X]
  exact he

/-- The common scalar and the cleared coefficients each fit this height. -/
def minorHeight (n b : ℕ) := (n+n+1+n+b)*(n+n+1+n)

/-- Exact integer representation of the normalized remainder. -/
theorem normalized_height (ha : A.natDegree ≤ n) (hb : B.natDegree ≤ n)
    (ca : ∀ i, |A.coeff i| ≤ (2:ℤ)^b) (cb : ∀ i, |B.coeff i| ≤ (2:ℤ)^b) :
    ∃ (c : ℤ) (W : ℤ[X]), c ≠ 0 ∧ |c| ≤ (2:ℤ)^minorHeight n b ∧
      (∀ i, |W.coeff i| ≤ (2:ℤ)^minorHeight n b) ∧
      W.map ℚ₀ = C (c:ℚ) * (C T.leadingCoeff⁻¹*Q) := by
  rcases h.base with ⟨_,ht,hq⟩ | hlt
  · refine ⟨1, B, one_ne_zero, by rw [abs_one]; exact one_le_pow₀ (by decide), ?_, ?_⟩
    · intro i
      apply (cb i).trans
      apply pow_le_pow_right₀ (by decide)
      unfold minorHeight
      exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by omega))
    · simp [ht,hq]
  obtain ⟨x,hx,hz⟩ := system_solution h ha hb hlt
  have hv : ∀ k, |(-(X^T.natDegree * B)).coeff k| ≤ (2:ℤ)^b := by
    intro k
    rw [coeff_neg, abs_neg, coeff_X_pow_mul']
    split
    · exact cb _
    · rw [abs_zero]; positivity
  have sol := system_bits (fun k i => (col A B i).coeff k) (-(X^T.natDegree * B)).coeff x
    (col_bound ca cb) hv hx (system_kernel h)
  simp only [Fintype.card_sum, Fintype.card_fin] at sol
  have hn : T.natDegree + P.natDegree ≤ n := h.balance.trans_le (natDegree_map_le.trans ha)
  have hpow : (2:ℤ)^((n+n+1+(T.natDegree+P.natDegree)+b)*(n+n+1+(T.natDegree+P.natDegree))) ≤
      (2:ℤ)^minorHeight n b := by unfold minorHeight; gcongr; norm_num
  obtain ⟨c,w,hc,hc',hw,heq⟩ := sol
  have hdeg : (C T.leadingCoeff⁻¹*Q).degree < ↑P.natDegree := by
    rw [degree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr h.pivot)), ← degree_eq_natDegree h.first]
    exact hlt
  exact ⟨c, pack (fun i => w (.inr (.inr i))), hc, hc'.trans hpow,
    pack_bits (fun i => (hw (.inr (.inr i))).trans hpow),
    pack_scaled hdeg (fun i => (heq (.inr (.inr i))).trans (by rw [hz]))⟩

omit h in
theorem int_size {c : ℤ} (hc : |c| ≤ (2:ℤ)^b) : c.natAbs.size ≤ b+1 := by
  rw [← Int.natCast_natAbs] at hc
  exact Nat.size_le.mpr ((show c.natAbs ≤ 2^b by exact_mod_cast hc).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))

theorem normalized_bits (ha : A.natDegree ≤ n) (hb : B.natDegree ≤ n)
    (ca : ∀ i, |A.coeff i| ≤ (2:ℤ)^b) (cb : ∀ i, |B.coeff i| ≤ (2:ℤ)^b) (i : ℕ) :
    Sized (minorHeight n b + 1) (Q.coeff i / T.leadingCoeff) := by
  obtain ⟨c,W,hc,hc',hw,he⟩ := normalized_height h ha hb ca cb
  have he' : (W.coeff i : ℚ) = c * (T.leadingCoeff⁻¹ * Q.coeff i) := by
    have hf := congrArg (fun p : ℚ[X] => p.coeff i) he
    simpa only [coeff_map, coeff_C_mul] using hf
  have hval : Q.coeff i / T.leadingCoeff = (W.coeff i : ℚ) / c := by
    rw [eq_div_iff (by exact_mod_cast hc : (c:ℚ) ≠ 0), he', div_eq_mul_inv]
    ring
  rw [hval]
  exact Sized.of_frac hc (int_size (hw i)) (int_size hc')

end
end PlanarHgas.Remainder
