import PlanarHgas.FactorHeightEntries
import PlanarHgas.FactorHeightCramer
import PlanarHgas.HermiteInteger

/-! Coefficient comparison for the Hermite system. There are deg G + deg B
unknowns. We use independent rows of the integer coefficient equations. -/

namespace PlanarHgas.FactorHeight

open Polynomial Finset

noncomputable section

variable {n b : ℕ} {R : Type*} [CommRing R]

def pack (u : Fin n → R) : R[X] := ∑ i, C (u i) * X ^ i.val

theorem coeff_pack (u : Fin n → R) (k : ℕ) :
    (pack u).coeff k = if h : k < n then u ⟨k, h⟩ else 0 := by
  rw [pack, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split
  · rename_i hk
    rw [sum_eq_single_of_mem (⟨k, hk⟩ : Fin n) (mem_univ _)]
    · simp
    · intro j _ hj
      rw [if_neg (show k ≠ j.val from fun e => hj (Fin.ext e.symm)), mul_zero]
  · rename_i hk
    refine sum_eq_zero fun j _ => ?_
    rw [if_neg (show k ≠ j.val by omega), mul_zero]

theorem degree_pack (u : Fin n → R) : (pack u).degree < ↑n := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_pack, dif_neg (not_lt.mpr hk)]

theorem pack_coeff {p : R[X]} (h : p.degree < ↑n) :
    pack (fun i : Fin n => p.coeff i.val) = p := by
  ext k
  rw [coeff_pack]
  split
  · rfl
  · exact ((degree_lt_iff_coeff_zero _ _).mp h k (by omega)).symm

theorem coeff_of_pack_zero {u : Fin n → R} (h : pack u = 0) (i : Fin n) : u i = 0 := by
  have he := congrArg (fun p : R[X] => p.coeff i.val) h
  simpa [coeff_pack, i.isLt] using he

theorem pack_scaled {u : Fin n → ℤ} {c : ℤ} {p : ℚ[X]} (h : p.degree < ↑n)
    (hu : ∀ i : Fin n, (u i : ℚ) = c * p.coeff i.val) :
    (pack u).map (algebraMap ℤ ℚ) = C (c : ℚ) * p := by
  ext k
  rw [coeff_map, coeff_pack, coeff_C_mul]
  split
  · rename_i hk
    exact hu ⟨k, hk⟩
  · rw [(degree_lt_iff_coeff_zero _ _).mp h k (by omega), mul_zero, map_zero]

theorem pack_bits {u : Fin n → ℤ} (hu : ∀ i, |u i| ≤ (2 : ℤ) ^ b) (k : ℕ) :
    |(pack u).coeff k| ≤ (2 : ℤ) ^ b := by
  rw [coeff_pack]
  split
  · exact hu _
  · rw [abs_zero]; positivity

variable {G B : ℤ[X]}

local notation "ι" => Fin G.natDegree ⊕ Fin B.natDegree
local notation "ℚ₀" => algebraMap ℤ ℚ

private theorem sum_columns (x : ι → ℚ) :
    let p := pack (fun i => x (.inl i))
    let r := pack (fun i => x (.inr i))
    let g := G.map ℚ₀
    let t := B.map ℚ₀
    (∑ i, C (x i) * (column G B i).map ℚ₀) =
      (p.derivative * g - p * g.derivative) * t + r * g ^ 2 := by
  dsimp only
  rw [Fintype.sum_sum_type]
  simp only [column, pack, Polynomial.map_mul, Polynomial.map_sub, ← derivative_map,
    Polynomial.map_pow, map_X, derivative_sum, derivative_C_mul, sum_mul, ← sum_sub_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    ring
  · apply sum_congr rfl
    intro i _
    ring

private theorem equations (x : ι → ℚ) (v : ℤ[X]) :
    let p := pack (fun i => x (.inl i))
    let r := pack (fun i => x (.inr i))
    let g := G.map ℚ₀
    let t := B.map ℚ₀
    (∀ k, ∑ i, ((column G B i).coeff k : ℚ) * x i = (v.coeff k : ℚ)) ↔
      (p.derivative * g - p * g.derivative) * t + r * g ^ 2 = v.map ℚ₀ := by
  dsimp only
  rw [← sum_columns x, Polynomial.ext_iff]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_map, mul_comm (x _)]
  rfl

private theorem trivial_kernel (hg : G ≠ 0) (hb : (B.map ℚ₀).Separable)
    (x : ι → ℚ) (hx : ∀ k, ∑ i, ((column G B i).coeff k : ℚ) * x i = 0) :
    x = 0 := by
  let p := pack (fun i => x (.inl i))
  let r := pack (fun i => x (.inr i))
  let g := G.map ℚ₀
  let t := B.map ℚ₀
  have he : (p.derivative * g - p * g.derivative) * t + r * g^2 = 0 := by
    simpa only [Polynomial.map_zero] using (equations x 0).mp (by simpa using hx)
  have hd : g * g ∣ (p.derivative * g - p * g.derivative) * t := by
    rw [eq_neg_of_add_eq_zero_left he, dvd_neg, ← sq]
    exact dvd_mul_left _ _
  have hi := FaithfulSMul.algebraMap_injective ℤ ℚ
  have hg' : g ≠ 0 := (Polynomial.map_ne_zero_iff hi).mpr hg
  have hdvd := Hermite.no_simple_derivative hg' (PerfectField.separable_iff_squarefree.mp hb) hd
  have hp : p = 0 := by
    apply eq_zero_of_dvd_of_degree_lt hdvd
    rw [degree_eq_natDegree hg', show g.natDegree = G.natDegree from
      natDegree_map_eq_of_injective hi G]
    exact degree_pack _
  have hr : r = 0 := by
    rw [hp, map_zero, zero_mul, zero_mul, sub_zero, zero_mul, zero_add] at he
    exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hg')
  funext i
  cases i with
  | inl j => exact coeff_of_pack_zero hp j
  | inr j => exact coeff_of_pack_zero hr j

/-- Apply Cramer's rule to a Hermite reduction with integral factors G and B.
Only R needs to be cleared for the output pair. -/
theorem clear_reduced_numerator {A D : ℤ[X]} {p r : ℚ[X]} {τ : ℕ}
    (h : Hermite.Reduction (A.map ℚ₀) (D.map ℚ₀) (G.map ℚ₀) (B.map ℚ₀) p r)
    (hd : D ≠ 0) (ha : A.natDegree ≤ D.natDegree)
    (ca : ∀ i, |A.coeff i| ≤ (2 : ℤ) ^ τ) (cd : ∀ i, |D.coeff i| ≤ (2 : ℤ) ^ τ) :
    let H := minorBits D.natDegree τ
    ∃ (c : ℤ) (U : ℤ[X]), c ≠ 0 ∧ |c| ≤ (2 : ℤ) ^ H ∧
      (∀ i, |U.coeff i| ≤ (2 : ℤ) ^ H) ∧ U.map ℚ₀ = C (c : ℚ) * r := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℚ
  have he : D = G * B := Polynomial.map_injective _ hi (by rw [h.factor, Polynomial.map_mul])
  have hne : G * B ≠ 0 := he ▸ hd
  obtain ⟨hg, hb⟩ := mul_ne_zero_iff.mp hne
  have hgd : G ∣ D := ⟨B, he⟩
  have hbd : B ∣ D := ⟨G, he.trans (mul_comm _ _)⟩
  have hgn := natDegree_le_of_dvd hgd hd
  have hbn := natDegree_le_of_dvd hbd hd
  have cg := factor_bits hd hgd cd
  have cb := factor_bits hd hbd cd
  have hcard : Fintype.card (ι) = D.natDegree := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, he, natDegree_mul hg hb]
  have hp : p.degree < ↑G.natDegree := by
    simpa only [degree_map_eq_of_injective hi, degree_eq_natDegree hg] using h.primitive
  have hr : r.degree < ↑B.natDegree := by
    simpa only [degree_map_eq_of_injective hi, degree_eq_natDegree hb] using h.proper
  let x : ι → ℚ := Sum.elim (fun i => p.coeff i.val) (fun i => r.coeff i.val)
  have hx : ∀ k, ∑ i, ((column G B i).coeff k : ℚ) * x i = ((A * G).coeff k : ℚ) := by
    apply (equations x (A * G)).mpr
    simp only [x, Sum.elim_inl, Sum.elim_inr, pack_coeff hp, pack_coeff hr, Polynomial.map_mul]
    exact h.identity.symm
  have sol := system_bits (fun k i => (column G B i).coeff k) (A * G).coeff x
    (column_bits hgn hbn cg cb) (rhs_bits ha hgn ca cg) hx (trivial_kernel hg h.separable)
  rw [hcard] at sol
  obtain ⟨c, w, hc, hc', hw, heq⟩ := sol
  exact ⟨c, pack (fun i => w (.inr i)), hc, hc', pack_bits (fun i => hw (.inr i)),
    pack_scaled hr (fun i => heq (.inr i))⟩

end
end PlanarHgas.FactorHeight
