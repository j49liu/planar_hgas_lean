import PlanarHgas.DenseProduct
import PlanarHgas.ResidueHeight

/-!
# Heights of the product labels in the trace test

For a product root `x * y^k` use the common integer scale `lc(A) * lc(B)^k`.
This makes the root integral even if either input has repeated factors.
The resulting bound is polynomial in both degrees, the input widths and
the exponent k. In the trace test k is bounded by the second degree.
-/

namespace PlanarHgas.DenseRat

open Polynomial Newton Slp.Emit

private theorem scaled_root {A : ℤ[X]} {τ : ℕ} (ha : A ≠ 0)
    (ca : ∀ i, |A.coeff i| ≤ (2 : ℤ)^τ) {z : ℂ} (hz : z ∈ poles A) :
    IsIntegral ℤ ((A.leadingCoeff : ℂ) * z) ∧
      ‖(A.leadingCoeff : ℂ) * z‖ ≤ (2 : ℝ)^(τ + τ + 1) := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  have he := (Polynomial.map_ne_zero_iff hi).mpr ha
  have hr := Multiset.mem_toFinset.mp hz
  have hp : aeval z A = 0 := by
    rw [aeval_def, ← eval_map]
    exact (mem_roots he).mp hr
  refine ⟨by simpa only [zsmul_eq_mul] using isIntegral_leadingCoeff_smul A z hp, ?_⟩
  have hl : 1 ≤ ‖(A.map (algebraMap ℤ ℂ)).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective hi]
    change 1 ≤ ‖(A.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr ha)
  have hb : ‖z‖ ≤ (2 : ℝ)^(τ+1) := by
    apply (root_size he hl (coeff_size ca) hr).trans
    rw [pow_succ, mul_two]
    exact add_le_add_left (one_le_pow₀ (by norm_num)) _
  rw [norm_mul, Complex.norm_intCast, add_assoc, pow_add]
  exact mul_le_mul (by exact_mod_cast ca A.natDegree) hb (norm_nonneg _) (by positivity)

def productFactorBits (k τ : ℕ) := (τ + τ + 1) + (τ + τ + 1)*k

private theorem product_scale {A B : ℤ[X]} {τ : ℕ} (k : ℕ) (ha : A ≠ 0) (hb : B ≠ 0)
    (ca : ∀ i, |A.coeff i| ≤ (2 : ℤ)^τ) (cb : ∀ i, |B.coeff i| ≤ (2 : ℤ)^τ) :
    let b := A.leadingCoeff * B.leadingCoeff^k
    let t := productFactorBits k τ
    b ≠ 0 ∧ |b| ≤ (2 : ℤ)^t ∧
      ∀ u ∈ poles A ×ˢ poles B, IsIntegral ℤ ((b : ℂ) * (u.1 * u.2^k)) ∧
        ‖(b : ℂ) * (u.1 * u.2^k)‖ ≤ (2 : ℝ)^t := by
  dsimp only
  refine ⟨mul_ne_zero (leadingCoeff_ne_zero.mpr ha)
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hb)), ?_, fun u hu => ?_⟩
  · rw [abs_mul, abs_pow, productFactorBits, pow_add, pow_mul]
    have h : (2 : ℤ)^τ ≤ (2 : ℤ)^(τ + τ + 1) :=
      pow_le_pow_right₀ (by decide) (by omega)
    exact mul_le_mul ((ca A.natDegree).trans h)
      (pow_le_pow_left₀ (abs_nonneg _) ((cb B.natDegree).trans h) _) (by positivity) (by positivity)
  · obtain ⟨hz, hw⟩ := Finset.mem_product.mp hu
    obtain ⟨hz', hzn⟩ := scaled_root ha ca hz
    obtain ⟨hw', hwn⟩ := scaled_root hb cb hw
    rw [Int.cast_mul, Int.cast_pow, mul_mul_mul_comm, ← mul_pow]
    refine ⟨hz'.mul (hw'.pow k), ?_⟩
    rw [norm_mul, norm_pow, productFactorBits, pow_add, pow_mul]
    exact mul_le_mul hzn (pow_le_pow_left₀ (norm_nonneg _) hwn _)
      (by positivity) (by positivity)

def productSlotBits (n k τ : ℕ) := n * (productFactorBits k τ + 1)

/-- Here n bounds the product of the two input degrees. -/
def productBits (n k τ : ℕ) :=
  let t := productSlotBits n k τ
  t + (n+1)*t + 1

theorem productBits_mono {m n k j t u : ℕ} (hm : m ≤ n) (hk : k ≤ j) (ht : t ≤ u) :
    productBits m k t ≤ productBits n j u := by
  unfold productBits productSlotBits productFactorBits
  dsimp only
  gcongr

variable {a b : List ℤ} {τ : ℕ}

theorem productMonic_slots (k : ℕ) (ha : intPoly a ≠ 0) (hb : intPoly b ≠ 0)
    (ca : ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^τ)
    (cb : ∀ i, |(intPoly b).coeff i| ≤ (2 : ℤ)^τ) :
    let n := (intPoly a).natDegree * (intPoly b).natDegree
    SlotBounds (productMonic a b k) (n+1) (productSlotBits n k τ) (productSlotBits n k τ) := by
  let A := intPoly a
  let B := intPoly b
  let n := A.natDegree * B.natDegree
  let s := poles A ×ˢ poles B
  let f := fun u : ℂ × ℂ => u.1 * u.2^k
  let l := A.leadingCoeff * B.leadingCoeff^k
  let t := productFactorBits k τ
  have hcard (P : ℤ[X]) : (poles P).card ≤ P.natDegree :=
    (Multiset.toFinset_card_le _).trans
      ((card_roots' (p := P.map (algebraMap ℤ ℂ))).trans natDegree_map_le)
  have hc : s.card ≤ n := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (hcard A) (hcard B)
  obtain ⟨hl, hl', hf⟩ := product_scale k ha hb ca cb
  have hu : |l ^ s.card| ≤ (2 : ℤ)^(s.card * (t+1)) := by
    rw [abs_pow, pow_mul']
    exact pow_le_pow_left₀ (abs_nonneg _) (hl'.trans
      (pow_le_pow_right₀ (by decide) (Nat.le_succ t))) _
  intro _ i
  have h := scaled_product s f hl' hf i
  have he : (∏ u ∈ s, (X - C (f u))) = (poly (productMonic a b k)).map (algebraMap ℝ ℂ) :=
    (productMonic_spec a b k ha hb).symm
  dsimp only at h
  rw [scaled_product_eq, he, coeff_C_mul, coeff_map, coeff_poly, ← Int.cast_pow, map_ratCast] at h
  obtain ⟨hn,hd⟩ := scaled_coefficient (pow_ne_zero _ hl) hu h.1 h.2
  have ht : s.card * (t+1) ≤ productSlotBits n k τ := Nat.mul_le_mul_right _ hc
  refine ⟨hn.trans (pow_le_pow_right₀ (by decide) ht),
    hd.trans (pow_le_pow_right₀ (by decide) ht), fun hi => ?_⟩
  have hlen := productList_length a b k
  rw [productList, clear, List.length_map] at hlen
  rw [List.getElem?_eq_none (hlen.trans hi)]
  rfl

theorem productList_bits (k : ℕ) (ha : intPoly a ≠ 0) (hb : intPoly b ≠ 0)
    (ca : ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^τ)
    (cb : ∀ i, |(intPoly b).coeff i| ≤ (2 : ℤ)^τ) :
    bits (productList a b k) ≤
      productBits ((intPoly a).natDegree * (intPoly b).natDegree) k τ := by
  have h := productMonic_slots k ha hb ca cb
  exact h.clear_bits h.common_le

/-- Bound the separation exponent used to isolate the selected product. -/
theorem productList_sepBits (k : ℕ) (ha : intPoly a ≠ 0) (hb : intPoly b ≠ 0)
    (ca : ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^τ)
    (cb : ∀ i, |(intPoly b).coeff i| ≤ (2 : ℤ)^τ) :
    let n := (intPoly a).natDegree * (intPoly b).natDegree
    sepBits (productList a b k) ≤ n * (simpleBits n (productBits n k τ) + 2*n) := by
  obtain ⟨hn, hd, _⟩ := productList_spec a b k ha hb
  have hs := simpleBits_mono hd (productList_bits k ha hb ca cb)
  exact (sepBits_le hn (bits_bound _)).trans
    (Nat.mul_le_mul hd (Nat.add_le_add hs (Nat.mul_le_mul_left _ hd)))

theorem productList_listBits (k : ℕ) (ha : intPoly a ≠ 0) (hb : intPoly b ≠ 0) :
    let L := listBits a + listBits b
    listBits (productList a b k) ≤ (L^2+1) * (productBits (L^2) k L + 1) := by
  intro L
  have h (p : List ℤ) (hp : listBits p ≤ L) :
      (intPoly p).natDegree ≤ L ∧ ∀ i, |(intPoly p).coeff i| ≤ (2 : ℤ)^L := by
    rw [← Slp.Emit.degree_eq]
    exact ⟨(degree_le_length p).trans ((listBits_bounds p).1.trans hp),
      fun i => (bits_bound p i).trans
        (pow_le_pow_right₀ (by decide) ((listBits_bounds p).2.trans hp))⟩
  obtain ⟨hd, ca⟩ := h a (Nat.le_add_right _ _)
  obtain ⟨he, cb⟩ := h b (Nat.le_add_left _ _)
  have hn := (Nat.mul_le_mul hd he).trans_eq (sq L).symm
  exact (listBits_le_length_mul _).trans (Nat.mul_le_mul
    ((productList_length a b k).trans (Nat.add_le_add_right hn _))
    (Nat.add_le_add_right ((productList_bits k ha hb ca cb).trans
      (productBits_mono hn le_rfl le_rfl)) _))

end PlanarHgas.DenseRat
