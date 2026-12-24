import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Tactic.LinearCombination

namespace PlanarHgas

open Polynomial
open scoped ComplexConjugate

noncomputable section

/-- Polynomial whose coefficients are conjugates of those of `P`. -/
def coeffConj (P : ℂ[X]) : ℂ[X] := P.map (starRingEnd ℂ)

theorem coeffConj_real (P : ℝ[X]) :
    coeffConj (P.map Complex.ofRealHom) = P.map Complex.ofRealHom := by
  ext n
  simp only [coeffConj, coeff_map]
  exact Complex.conj_ofReal _

theorem coeffConj_twice (P : ℂ[X]) : coeffConj (coeffConj P) = P := by
  ext n
  simp only [coeffConj, coeff_map, Complex.conj_conj]

theorem coeffConj_degree (P : ℂ[X]) : (coeffConj P).natDegree = P.natDegree :=
  natDegree_map _

theorem coeffConj_roots (P : ℂ[X]) :
    (coeffConj P).roots = P.roots.map (starRingEnd ℂ) :=
  (IsAlgClosed.splits P).roots_map _

theorem coeffConj_lower {U : ℂ[X]} (hu : ∀ z ∈ U.roots, 0 < z.im) :
    ∀ z ∈ (coeffConj U).roots, z.im < 0 := by
  rw [coeffConj_roots]
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
  rw [Complex.conj_im]
  exact neg_lt_zero.mpr (hu w hw)

private theorem real_roots_partition {D : ℝ[X]} (hne : ∀ t : ℝ, D.eval t ≠ 0) :
    let r := (D.map Complex.ofRealHom).roots
    let s := r.filter (fun z => 0 < z.im)
    r = s + s.map (starRingEnd ℂ) := by
  classical
  let r := (D.map Complex.ofRealHom).roots
  have hc : r.map (starRingEnd ℂ) = r := by
    unfold r
    rw [← coeffConj_roots, coeffConj_real]
  have hnon (z : ℂ) (hz : z ∈ r) : z.im ≠ 0 := by
    intro hz0
    have hD : D ≠ 0 := by
      intro h
      exact hne 0 (by rw [h, eval_zero])
    have he := (mem_roots (show D.map Complex.ofRealHom ≠ 0 from
      mt (Polynomial.map_eq_zero Complex.ofRealHom).mp hD)).mp hz
    have hei : z = Complex.ofRealHom z.re := Complex.ext rfl hz0
    change (D.map Complex.ofRealHom).eval z = 0 at he
    rw [hei, eval_map, eval₂_at_apply] at he
    exact Complex.ofReal_ne_zero.mpr (hne z.re) he
  let upper := fun z : ℂ => 0 < z.im
  let lower := fun z : ℂ => ¬ upper z
  have hpair : r.filter lower = (r.filter upper).map (starRingEnd ℂ) := by
    calc
      r.filter lower = (r.map (starRingEnd ℂ)).filter lower := by rw [hc]
      _ = _ := by
        rw [Multiset.filter_map]
        congr 1
        apply Multiset.filter_congr
        intro z hz
        simp only [Function.comp_apply, lower, upper, Complex.conj_im, not_lt, neg_nonpos]
        exact (le_iff_lt_or_eq.trans (or_iff_left (Ne.symm (hnon z hz))))
  exact (Multiset.filter_add_not upper r).symm.trans
    (congrArg (r.filter upper + ·) hpair)

/-- The unique monic factor determined by the upper roots, with multiplicities. -/
theorem upper_factor {D : ℝ[X]} {m : ℕ} (hdeg : D.natDegree = 2 * m)
    (hne : ∀ t : ℝ, D.eval t ≠ 0) :
    ∃! U : ℂ[X], U.Monic ∧ U.natDegree = m ∧ (∀ z ∈ U.roots, 0 < z.im) ∧
      D.map Complex.ofRealHom = C (D.leadingCoeff : ℂ) * (U * coeffConj U) := by
  classical
  let P := D.map Complex.ofRealHom
  let s := P.roots.filter (fun z => 0 < z.im)
  let U : ℂ[X] := (s.map (fun z => X - C z)).prod
  have hm : U.Monic := monic_multisetProd_X_sub_C _
  have hr : U.roots = s := roots_multiset_prod_X_sub_C _
  have hD : D ≠ 0 := by
    intro h
    exact hne 0 (by rw [h, eval_zero])
  have hlc : (D.leadingCoeff : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hD)
  have hmul : P = C (D.leadingCoeff : ℂ) * (U * coeffConj U) := by
    have hpart : P.roots = U.roots + (coeffConj U).roots := by
      rw [coeffConj_roots, hr]
      exact real_roots_partition hne
    refine (IsAlgClosed.splits P).eq_prod_roots.trans ?_
    rw [hpart, Multiset.map_add, Multiset.prod_add,
      ← (IsAlgClosed.splits U).eq_prod_roots_of_monic hm,
      ← (IsAlgClosed.splits (coeffConj U)).eq_prod_roots_of_monic (hm.map _)]
    rw [show P.leadingCoeff = (D.leadingCoeff : ℂ) from leadingCoeff_map _]
  have hdu : U.natDegree = m := by
    have h := congrArg natDegree hmul
    rw [natDegree_C_mul hlc, natDegree_mul hm.ne_zero (show coeffConj U ≠ 0 from (hm.map _).ne_zero),
      coeffConj_degree, show P.natDegree = D.natDegree from natDegree_map _, hdeg] at h
    omega
  refine ⟨U, ⟨hm, hdu, ?_, hmul⟩, ?_⟩
  · rw [hr]
    exact fun _ hz => (Multiset.mem_filter.mp hz).2
  · rintro V ⟨hV, _, hupper, he⟩
    have hfilter : s = V.roots := by
      unfold s P
      rw [he, roots_C_mul _ hlc, roots_mul (mul_ne_zero hV.ne_zero (show coeffConj V ≠ 0 from (hV.map _).ne_zero)),
        Multiset.filter_add, Multiset.filter_eq_self.mpr hupper,
        Multiset.filter_eq_nil.mpr (fun z hz => not_lt.mpr (coeffConj_lower hupper z hz).le),
        add_zero]
    exact ((IsAlgClosed.splits V).eq_prod_roots_of_monic hV).trans (by rw [← hfilter])

/-- Conjugation sends upper roots to lower roots, so the two factors are coprime. -/
theorem upper_factor_coprime {U : ℂ[X]} (hU : U.Monic)
    (hu : ∀ z ∈ U.roots, 0 < z.im) : IsCoprime U (coeffConj U) := by
  classical
  have hl := coeffConj_lower hu
  have hprod (P : ℂ[X]) (hm : P.Monic) :
      P = ∏ z ∈ P.roots.toFinset, (X - C z) ^ P.rootMultiplicity z :=
    ((IsAlgClosed.splits P).eq_prod_roots_of_monic hm).trans prod_multiset_root_eq_finset_root
  conv_lhs => rw [hprod U hU]
  conv_rhs => rw [hprod (coeffConj U) (hU.map _)]
  apply IsCoprime.prod_left
  intro z hz
  apply IsCoprime.prod_right
  intro w hw
  have hzw : z ≠ w := by
    intro he
    subst w
    exact (hu z (Multiset.mem_toFinset.mp hz)).not_ge (hl z (Multiset.mem_toFinset.mp hw)).le
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hzw).isUnit).pow

/-- Uniqueness of the numerator over the first factor. The numerator over the
second factor need not satisfy a degree bound for this argument. -/
theorem factor_left_unique {U B W V W' V' : ℂ[X]} (hc : IsCoprime U B)
    (hw : W.natDegree < U.natDegree) (hw' : W'.natDegree < U.natDegree)
    (he : W * B + V * U = W' * B + V' * U) : W = W' := by
  have hd : U ∣ W - W' := by
    apply hc.dvd_of_dvd_mul_right
    refine ⟨V' - V, ?_⟩
    linear_combination he
  by_contra hn
  have hle := natDegree_le_of_dvd hd (sub_ne_zero.mpr hn)
  exact (lt_irrefl U.natDegree)
    (hle.trans_lt ((natDegree_sub_le W W').trans_lt (max_lt hw hw')))

private theorem conj_sum (W V U : ℂ[X]) :
    coeffConj (W * coeffConj U + V * U) =
      coeffConj V * coeffConj U + coeffConj W * U := by
  change (W * coeffConj U + V * U).map (starRingEnd ℂ) = _
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, add_comm]
  exact congrArg (coeffConj V * coeffConj U + ·)
    (congrArg (coeffConj W * ·) (coeffConj_twice U))

private theorem decompose_real {F U : ℂ[X]} (hU : U.Monic)
    (hc : IsCoprime U (coeffConj U)) (hF : coeffConj F = F)
    (hd : F.natDegree + 2 ≤ 2 * U.natDegree) :
    ∃ W : ℂ[X], W.natDegree < U.natDegree ∧ F = W * coeffConj U + coeffConj W * U := by
  have h1 : U ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hd
    omega
  obtain ⟨g, h, hgh⟩ := hc
  let W := (F * h) %ₘ U
  let V := F * g + (F * h /ₘ U) * coeffConj U
  have hw : W.natDegree < U.natDegree := natDegree_modByMonic_lt _ hU h1
  have he : F = W * coeffConj U + V * U := by
    unfold W V
    linear_combination -F * hgh - coeffConj U * modByMonic_add_div (F * h) U
  have hv : V.natDegree < U.natDegree := by
    by_cases hv0 : V = 0
    · rw [hv0, natDegree_zero]
      omega
    have hprod : V * U = F - W * coeffConj U := by rw [he, add_sub_cancel_left]
    have hle := natDegree_sub_le F (W * coeffConj U)
    have hbound := natDegree_mul_le (p := W) (q := coeffConj U)
    rw [← hprod, natDegree_mul hv0 hU.ne_zero] at hle
    rw [coeffConj_degree] at hbound
    omega
  have he' : F = coeffConj V * coeffConj U + coeffConj W * U := by
    exact hF.symm.trans ((congrArg coeffConj he).trans (conj_sum W V U))
  have hc' : IsCoprime U (coeffConj U) := ⟨g, h, hgh⟩
  have hwv := factor_left_unique hc' hw
    (show (coeffConj V).natDegree < U.natDegree by rw [coeffConj_degree]; exact hv)
    (he.symm.trans he')
  exact ⟨W, hw, he.trans (by rw [hwv, coeffConj_twice])⟩

/-- The real numerator has a unique conjugate-symmetric decomposition. -/
theorem factor_numerator {A : ℝ[X]} {U : ℂ[X]} {l : ℝ}
    (hl : l ≠ 0) (hU : U.Monic) (hu : ∀ z ∈ U.roots, 0 < z.im)
    (hd : A.natDegree + 2 ≤ 2 * U.natDegree) :
    ∃! W : ℂ[X], W.natDegree < U.natDegree ∧
      A.map Complex.ofRealHom = C (l : ℂ) * (W * coeffConj U + coeffConj W * U) := by
  let F := C (l : ℂ)⁻¹ * A.map Complex.ofRealHom
  have hF : coeffConj F = F := by
    unfold F coeffConj
    rw [Polynomial.map_mul, Polynomial.map_C, map_inv₀, Complex.conj_ofReal]
    exact congrArg (C (l : ℂ)⁻¹ * ·) (coeffConj_real A)
  have hfd : F.natDegree + 2 ≤ 2 * U.natDegree := by
    have hle : F.natDegree ≤ (A.map Complex.ofRealHom).natDegree := natDegree_C_mul_le _ _
    rw [natDegree_map] at hle
    omega
  have hc := upper_factor_coprime hU hu
  obtain ⟨W, hw, he⟩ := decompose_real hU hc hF hfd
  have hn := Complex.ofReal_ne_zero.mpr hl
  have he' : A.map Complex.ofRealHom = C (l : ℂ) * (W * coeffConj U + coeffConj W * U) := by
    rw [← he]
    unfold F
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hn, C_1, one_mul]
  refine ⟨W, ⟨hw, he'⟩, ?_⟩
  rintro W' ⟨hw', h'⟩
  exact factor_left_unique hc hw' hw (mul_left_cancel₀ (C_ne_zero.mpr hn) (h'.symm.trans he'))

private theorem top_mul_monic {U W : ℂ[X]} {m : ℕ} (hU : U.Monic)
    (hdeg : U.natDegree = m) (hw : W.natDegree < m) :
    (W * U).coeff (2 * m - 1) = W.coeff (m - 1) := by
  by_cases he : W.natDegree = m - 1
  · have hi : 2 * m - 1 = W.natDegree + U.natDegree := by omega
    rw [hi, coeff_mul_degree_add_degree, hU.leadingCoeff, mul_one, ← he, coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (show (W * U).natDegree < 2 * m - 1 from
      natDegree_mul_le.trans_lt (by omega)), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Comparing the coefficients of degree `2m-1` in the numerator identity. -/
theorem factor_top_pure_imaginary {A : ℝ[X]} {U W : ℂ[X]} {m : ℕ} {l : ℝ}
    (hl : l ≠ 0) (hU : U.Monic) (hdeg : U.natDegree = m) (hw : W.natDegree < m)
    (hd : A.natDegree + 2 ≤ 2 * m)
    (he : A.map Complex.ofRealHom = C (l : ℂ) * (W * coeffConj U + coeffConj W * U)) :
    (W.coeff (m - 1)).re = 0 := by
  have h0 : (A.map Complex.ofRealHom).coeff (2 * m - 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_map]; omega)
  have hcU : (coeffConj U).Monic := hU.map _
  have hcdeg := (coeffConj_degree U).trans hdeg
  have hcw : (coeffConj W).natDegree < m := by rw [coeffConj_degree]; exact hw
  rw [he, coeff_C_mul, coeff_add, top_mul_monic hcU hcdeg hw,
    top_mul_monic hU hdeg hcw, mul_eq_zero] at h0
  have ht := congrArg Complex.re (h0.resolve_left (Complex.ofReal_ne_zero.mpr hl))
  simp only [coeffConj, coeff_map, Complex.add_re, Complex.conj_re, Complex.zero_re] at ht
  exact (add_self_eq_zero.mp ht)

/-- The factorisation certificate for real polynomials of the prescribed degrees.
Both witnesses are unique even when roots repeat. -/
theorem factor_certificate {A D : ℝ[X]} {m : ℕ} (hm : 0 < m)
    (hdeg : D.natDegree = 2 * m) (ha : A.natDegree ≤ 2 * m - 2)
    (hne : ∀ t : ℝ, D.eval t ≠ 0) :
    ∃! U : ℂ[X], U.Monic ∧ U.natDegree = m ∧ (∀ z ∈ U.roots, 0 < z.im) ∧
      D.map Complex.ofRealHom = C (D.leadingCoeff : ℂ) * (U * coeffConj U) ∧
      ∃! W : ℂ[X], W.natDegree < m ∧ A.map Complex.ofRealHom =
        C (D.leadingCoeff : ℂ) * (W * coeffConj U + coeffConj W * U) := by
  obtain ⟨U, ⟨hu, hdu, hp, he⟩, huniq⟩ := upper_factor hdeg hne
  have hl : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro h
    exact hne 0 (by rw [h, eval_zero]))
  refine ⟨U, ⟨hu, hdu, hp, he, ?_⟩, ?_⟩
  · simpa only [hdu] using factor_numerator (A := A) hl hu hp (by omega)
  · exact fun V hv => huniq V ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩

end

end PlanarHgas
