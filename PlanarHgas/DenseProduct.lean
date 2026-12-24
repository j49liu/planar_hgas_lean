import PlanarHgas.DenseResidues
import PlanarHgas.SimpleHeight

/-!
# A polynomial for pairwise products of labelled roots

After removing repeated roots from each input polynomial, compute power
sums of the products `x * y^k` as products of two power sums. The remainder
functional computes each of the latter without approximating any roots.
Newton's identities give all coefficients, including multiplicities when
distinct pairs yield the same product.
-/

namespace PlanarHgas.DenseRat

open Polynomial Newton

/-- Sum of the jth powers of the roots of a separable polynomial. -/
def rootPower (a : List ℚ) (j : ℕ) : ℚ :=
  let r := rem (shift j (deriv a)) a
  r[deg a - 1]?.getD 0 / lc a

private theorem rootPower_eq (a : List ℚ) (j : ℕ) :
    (rootPower a j : ℂ) =
      ell ((poly a).map (algebraMap ℝ ℂ))
        ((X ^ j * (poly a).derivative).map (algebraMap ℝ ℂ)) := by
  rw [ell_map, ← poly_deriv, ← poly_shift, ell, ← poly_rem, coeff_poly, ← lc_eq, ← deg_eq,
    rootPower]
  simp

theorem rootPower_spec {a : List ℤ} (hs : ((intPoly a).map (algebraMap ℤ ℂ)).Separable)
    (j : ℕ) : (rootPower (asRat a) j : ℂ) = ∑ z ∈ poles (intPoly a), z ^ j := by
  rw [rootPower_eq, Polynomial.map_mul, Polynomial.map_pow, map_X, ← derivative_map,
    complex_asRat, ell_eq_sum hs]
  refine Finset.sum_congr rfl fun z hz => ?_
  have he := (mem_roots hs.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  rw [eval_mul, eval_pow, eval_X]
  apply mul_div_cancel_right₀
  rw [← coe_aeval_eq_eval]
  exact hs.aeval_derivative_ne_zero (by rw [coe_aeval_eq_eval]; exact he)

private theorem simple_poles {a : List ℤ} (ha : intPoly a ≠ 0) :
    ((intPoly (simpleList a)).map (algebraMap ℤ ℂ)).Separable ∧
    poles (intPoly (simpleList a)) = poles (intPoly a) := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℝ
  have hs := simpleList_separable (a := a) (by
    rw [← cast_intPoly]
    exact (Polynomial.map_ne_zero_iff hi).mpr ha)
  have hc := (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℂ)).mpr ha
  refine ⟨hs, ?_⟩
  ext z
  rw [poles, poles, Multiset.mem_toFinset, Multiset.mem_toFinset, mem_roots hs.ne_zero,
    mem_roots hc, IsRoot.def, IsRoot.def, simpleList_roots]

/-- Monic polynomial over ℚ, with power sums cached for Newton's identities. -/
def productMonic (a b : List ℤ) (k : ℕ) : List ℚ :=
  let A := asRat (simpleList a)
  let B := asRat (simpleList b)
  let n := deg A * deg B
  let p := fun j => rootPower A j * rootPower B (k*j)
  let table := (List.range (n + 1)).map p
  vietaList (lookupPower table p) n

/-- Ascending integer coefficients of a polynomial annihilating `x * y^k`. -/
def productList (a b : List ℤ) (k : ℕ) : List ℤ :=
  let p := productMonic a b k
  clear (common p) p

theorem productList_length (a b : List ℤ) (k : ℕ) :
    (productList a b k).length ≤ (intPoly a).natDegree * (intPoly b).natDegree + 1 := by
  simp only [productList, clear, List.length_map, productMonic, vietaList_length, deg_asRat]
  exact Nat.add_le_add_right (Nat.mul_le_mul (simpleList_degree a) (simpleList_degree b)) _

theorem productMonic_spec (a b : List ℤ) (k : ℕ) (ha : intPoly a ≠ 0) (hb : intPoly b ≠ 0) :
    (poly (productMonic a b k)).map (algebraMap ℝ ℂ) =
      ∏ u ∈ poles (intPoly a) ×ˢ poles (intPoly b), (X - C (u.1 * u.2^k)) := by
  let s := poles (intPoly a) ×ˢ poles (intPoly b)
  let f := fun u : ℂ × ℂ => u.1 * u.2^k
  let n := deg (asRat (simpleList a)) * deg (asRat (simpleList b))
  let p := fun j => rootPower (asRat (simpleList a)) j * rootPower (asRat (simpleList b)) (k*j)
  obtain ⟨hA, heA⟩ := simple_poles ha
  obtain ⟨hB, heB⟩ := simple_poles hb
  have hn : n = Fintype.card ↥s := by
    rw [Fintype.card_coe, Finset.card_product, ← heA, ← heB, poles_card hA, poles_card hB]
    simp only [n, deg_asRat]
  have hp (j : ℕ) (_ : j ≤ n) : (p j : ℂ) = ∑ u : s, f u ^ j := by
    rw [Finset.univ_eq_attach, Finset.sum_attach s (fun u => f u ^ j), Finset.sum_product]
    unfold p f
    rw [Rat.cast_mul, rootPower_spec hA, rootPower_spec hB, heA, heB]
    simp only [Finset.sum_mul, Finset.mul_sum, pow_mul, mul_pow]
    rw [Finset.sum_comm]
  simp only [productMonic, lookupPower_eq]
  rw [vietaList_spec (fun u : s => f u) p n hn hp, Finset.univ_eq_attach]
  exact Finset.prod_attach s (fun u => X - C (f u))

theorem productList_map (a b : List ℤ) (k : ℕ) (ha : intPoly a ≠ 0) (hb : intPoly b ≠ 0) :
    (intPoly (productList a b k)).map (algebraMap ℤ ℂ) =
      C (common (productMonic a b k) : ℂ) *
        ∏ u ∈ poles (intPoly a) ×ˢ poles (intPoly b), (X - C (u.1 * u.2^k)) := by
  rw [IsScalarTower.algebraMap_eq ℤ ℝ ℂ, ← Polynomial.map_map, productList,
    clear_eq _ (fun _ hx => dvd_common hx), Polynomial.map_mul, Polynomial.map_C,
    productMonic_spec a b k ha hb, map_natCast]

theorem productList_complex (a b : List ℤ) (k : ℕ) (ha : intPoly a ≠ 0) (hb : intPoly b ≠ 0) :
    intPoly (productList a b k) ≠ 0 ∧
    (intPoly (productList a b k)).natDegree ≤ (intPoly a).natDegree * (intPoly b).natDegree ∧
    ∀ x y : ℂ, ((intPoly a).map (algebraMap ℤ ℂ)).eval x = 0 →
      ((intPoly b).map (algebraMap ℤ ℂ)).eval y = 0 →
      ((intPoly (productList a b k)).map (algebraMap ℤ ℂ)).eval (x * y^k) = 0 := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hc : (common (productMonic a b k) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (common_pos _).ne'
  refine ⟨?_, ?_, fun x y hx hy => ?_⟩
  · have hm : (∏ u ∈ poles (intPoly a) ×ˢ poles (intPoly b), (X - C (u.1 * u.2^k))).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    intro he
    apply mul_ne_zero (C_ne_zero.mpr hc) hm.ne_zero
    rw [← productList_map a b k ha hb, he, Polynomial.map_zero]
  · apply natDegree_le_of_degree_le
    rw [degree_le_iff_coeff_zero]
    intro i hi'
    rw [Nat.cast_lt] at hi'
    rw [coeff_intPoly, List.getElem?_eq_none ((productList_length a b k).trans hi')]
    rfl
  · have hx' : x ∈ poles (intPoly a) :=
      Multiset.mem_toFinset.mpr ((mem_roots ((Polynomial.map_ne_zero_iff hi).mpr ha)).mpr hx)
    have hy' : y ∈ poles (intPoly b) :=
      Multiset.mem_toFinset.mpr ((mem_roots ((Polynomial.map_ne_zero_iff hi).mpr hb)).mpr hy)
    have hm : (x,y) ∈ poles (intPoly a) ×ˢ poles (intPoly b) := Finset.mem_product.mpr ⟨hx',hy'⟩
    rw [productList_map a b k ha hb, eval_mul, eval_prod]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero hm
    rw [eval_sub, eval_X, eval_C, sub_self]

private theorem real_root_complex (P : ℤ[X]) (x : ℝ) :
    (P.map (algebraMap ℤ ℂ)).eval (x : ℂ) = 0 ↔ (P.map (algebraMap ℤ ℝ)).eval x = 0 := by
  rw [IsScalarTower.algebraMap_eq ℤ ℝ ℂ, ← Polynomial.map_map, eval_map]
  change eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ x) _ = 0 ↔ _
  rw [eval₂_at_apply, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]

theorem productList_spec (a b : List ℤ) (k : ℕ) (ha : intPoly a ≠ 0) (hb : intPoly b ≠ 0) :
    intPoly (productList a b k) ≠ 0 ∧
    (intPoly (productList a b k)).natDegree ≤ (intPoly a).natDegree * (intPoly b).natDegree ∧
    ∀ x y : ℝ, ((intPoly a).map (algebraMap ℤ ℝ)).eval x = 0 →
      ((intPoly b).map (algebraMap ℤ ℝ)).eval y = 0 →
      ((intPoly (productList a b k)).map (algebraMap ℤ ℝ)).eval (x * y^k) = 0 := by
  obtain ⟨hn, hd, h⟩ := productList_complex a b k ha hb
  refine ⟨hn, hd, fun x y hx hy => ?_⟩
  rw [← real_root_complex, Complex.ofReal_mul, Complex.ofReal_pow]
  exact h x y ((real_root_complex _ _).mpr hx) ((real_root_complex _ _).mpr hy)

end PlanarHgas.DenseRat
