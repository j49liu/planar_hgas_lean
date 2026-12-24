import PlanarHgas.ProductLabel
import PlanarHgas.ProductHeight
import PlanarHgas.ApproxSize
import PlanarHgas.BitAlgHeight

/-!
# Sizes of product labels in the trace test

Both original labels fit a common input budget L and the exponent lies
in the row of the second label. Bound the new square-free polynomial,
the number of bisections, and the reduced rational endpoints separately.
-/

namespace PlanarHgas.DenseRat

open Polynomial Subdivision Slp.Emit BitWords

/-- Coefficient bits after taking the square-free part of the product. -/
def productCoeffBits (L : ℕ) := simpleBits (L^2) (productBits (L^2) L L)

/-- Exponent used to isolate the product root. -/
def productGapBits (L : ℕ) := L^2 * (productCoeffBits L + 2*L^2)

/-- Requested precision in the two input approximations. -/
def pairPrecisionBits (L : ℕ) := productGapBits L + 2 + (L+1) + (L+1+1)*(L+1)

def productEndpointBits (L : ℕ) :=
  let h := approxBits L (pairPrecisionBits L)
  h + (h*L+1) + (productGapBits L + 1 + 2) + 1

/-- A single size parameter for the call to minimal-polynomial recovery. -/
def productLabelCost (L : ℕ) := L^2 + 1 + productCoeffBits L + productEndpointBits L

theorem productLabelCost_mono {L M : ℕ} (h : L ≤ M) :
    productLabelCost L ≤ productLabelCost M := by
  have hc : productCoeffBits L ≤ productCoeffBits M :=
    simpleBits_mono (Nat.pow_le_pow_left h 2) (productBits_mono (Nat.pow_le_pow_left h 2) h h)
  unfold productLabelCost productEndpointBits approxBits pairPrecisionBits productGapBits
  dsimp only
  gcongr

variable {L k : ℕ} {s t : Summand} {x y : ℝ}

private theorem productPolynomial_bounds (hx : (labelOf s).represents x)
    (hy : (labelOf t).represents y) (hs : SummandBound L s) (ht : SummandBound L t)
    (hk : k < deg (asRat t.2.1)) :
    let p := productList s.2.1 t.2.1 k
    (intPoly (simpleList p)).natDegree ≤ L^2 ∧
    (simpleList p).length ≤ L^2 + 1 ∧
    bits (simpleList p) ≤ productCoeffBits L ∧
    sepBits p ≤ productGapBits L := by
  have ha := labelled_nonzero hx
  have hb := labelled_nonzero hy
  obtain ⟨hn, hd, _⟩ := productList_spec _ _ k ha hb
  have hm := (Nat.mul_le_mul hs.degree ht.degree).trans_eq (sq L).symm
  rw [deg_asRat] at hk
  have he := hk.le.trans ht.degree
  have hc := (productList_bits k ha hb hs.coeffs ht.coeffs).trans
    (productBits_mono hm he le_rfl)
  have hg := hd.trans hm
  have hu := (simpleList_bits hn (bits_bound _)).trans (simpleBits_mono hg hc)
  refine ⟨(simpleList_degree _).trans hg, (simpleList_length _).trans (Nat.add_le_add_right hg _),
    hu, ?_⟩
  exact (sepBits_le hn (bits_bound _)).trans
    (Nat.mul_le_mul hg (Nat.add_le_add (simpleBits_mono hg hc) (Nat.mul_le_mul_left 2 hg)))

theorem pairBitsNeeded_le (hs : SummandBound L s) (ht : SummandBound L t)
    (hk : k < deg (asRat t.2.1)) {b : ℕ} (hb : b ≤ productGapBits L) :
    pairBitsNeeded s t k b ≤ pairPrecisionBits L := by
  rw [deg_asRat] at hk
  have he := hk.le.trans ht.degree
  have hm := max_le (coarse_le hs.left hs.right) (coarse_le ht.left ht.right)
  unfold pairBitsNeeded pairPrecisionBits
  gcongr

private theorem pair_endpoints (hs : SummandBound L s) (ht : SummandBound L t)
    (hk : k < deg (asRat t.2.1)) {b : ℕ} (hb : b ≤ productGapBits L) :
    let η := 1 / (2 : ℚ)^b
    Sized (productEndpointBits L) (pairMid s t k b - η/2) ∧
    Sized (productEndpointBits L) (pairMid s t k b + η/2) := by
  have hp := pairBitsNeeded_le hs ht hk hb
  have hu := (approx_size hs.left hs.right _).mono (approxBits_mono le_rfl hp)
  have hv := (approx_size ht.left ht.right _).mono (approxBits_mono le_rfl hp)
  rw [deg_asRat] at hk
  have hw := (hv.pow k).mono (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (hk.le.trans ht.degree)) 1)
  have hη : Sized (productGapBits L + 1) (1 / (2 : ℚ)^b) := by
    rw [one_div]
    exact (Sized.two_pow _).inv.mono (Nat.add_le_add_right hb 1)
  exact ⟨(hu.mul hw).sub (hη.div Sized.two), (hu.mul hw).add (hη.div Sized.two)⟩

private theorem interval_size (hs : SummandBound L s) (ht : SummandBound L t)
    (hk : k < deg (asRat t.2.1)) (p : List ℤ)
    (hd : (intPoly (simpleList p)).natDegree ≤ L^2) (hl : (simpleList p).length ≤ L^2 + 1)
    (hc : bits (simpleList p) ≤ productCoeffBits L) (hb : sepBits p ≤ productGapBits L) :
    let u := intervalForProduct s t k p
    (intPoly u.2.1).natDegree ≤ L^2 ∧ u.2.1.length ≤ L^2+1 ∧
    bits u.2.1 ≤ productCoeffBits L ∧
    Sized (productEndpointBits L) u.2.2.1 ∧ Sized (productEndpointBits L) u.2.2.2 := by
  exact ⟨hd,hl,hc,pair_endpoints hs ht hk hb⟩

/-- Explicit bounds on the input lists and endpoints for a single trace term. -/
theorem productLabel_size (hx : (labelOf s).represents x) (hy : (labelOf t).represents y)
    (hs : SummandBound L s) (ht : SummandBound L t) (hk : k < deg (asRat t.2.1)) :
    let u := productLabel s t k
    (intPoly u.2.1).natDegree ≤ L^2 ∧ u.2.1.length ≤ L^2+1 ∧
    bits u.2.1 ≤ productCoeffBits L ∧
    Sized (productEndpointBits L) u.2.2.1 ∧ Sized (productEndpointBits L) u.2.2.2 := by
  obtain ⟨hd,hl,hc,hb⟩ := productPolynomial_bounds hx hy hs ht hk
  unfold productLabel
  exact interval_size hs ht hk _ hd hl hc hb

theorem productLabel_bound (hx : (labelOf s).represents x) (hy : (labelOf t).represents y)
    (hs : SummandBound L s) (ht : SummandBound L t) (hk : k < deg (asRat t.2.1)) :
    SummandBound (productLabelCost L) (productLabel s t k) := by
  obtain ⟨hd,_,hc,hl,hr⟩ := productLabel_size hx hy hs ht hk
  have he : productEndpointBits L ≤ productLabelCost L := Nat.le_add_left _ _
  have ha : L^2 ≤ productLabelCost L := by unfold productLabelCost; omega
  have hb : productCoeffBits L ≤ productLabelCost L := by unfold productLabelCost; omega
  exact ⟨Sized.one.mono (by unfold productLabelCost; omega), hl.mono he, hr.mono he, hd.trans ha,
    fun i => (bits_bound _ i).trans (pow_le_pow_right₀ (by decide) (hc.trans hb))⟩

theorem productLabel_input (hx : (labelOf s).represents x) (hy : (labelOf t).represents y)
    (hs : SummandBound L s) (ht : SummandBound L t) (hk : k < deg (asRat t.2.1)) :
    let u := productLabel s t k
    u.2.1.length ≤ productLabelCost L ∧ bits u.2.1 ≤ productLabelCost L ∧
    SummandBound (productLabelCost L) u := by
  obtain ⟨_,hl,hc,_⟩ := productLabel_size hx hy hs ht hk
  exact ⟨hl.trans (by unfold productLabelCost; omega), hc.trans (by unfold productLabelCost; omega),
    productLabel_bound hx hy hs ht hk⟩

end PlanarHgas.DenseRat

namespace PlanarHgas.BitWords
open DenseRat Slp.Emit Subdivision

variable {w : Word} {b : ℚ} {ts : List Summand} {s t : Summand}

/-- This also covers the constant term inserted by the trace test. -/
theorem traceSummand_bound (hw : readAlg w = some (b,ts)) (hs : s ∈ unitTerm b :: ts) :
    SummandBound (w.length+2) s := by
  obtain ⟨hb,_,ht⟩ := readAlg_bound hw
  rcases List.mem_cons.mp hs with rfl | hs
  · have he : bits (unitTerm b).2.1 ≤ w.length+2 := by
      change bits [-1,1] ≤ w.length+2
      exact (show bits [-1,1] ≤ 2 by decide).trans (by omega)
    refine ⟨hb.mono (by omega), Sized.zero.mono (by omega), Sized.two.mono (by omega), ?_,
      fun i => (bits_bound _ i).trans (pow_le_pow_right₀ (by decide) he)⟩
    rw [← Slp.Emit.degree_eq]
    exact (degree_le_length _).trans (show 2 ≤ w.length+2 by omega)
  · have h := ht s hs
    exact ⟨h.weight.mono (by omega),h.left.mono (by omega),h.right.mono (by omega),
      h.degree.trans (by omega),fun i => (h.coeffs i).trans (pow_le_pow_right₀ (by decide)
        (by omega))⟩

theorem readAlg_productLabel_input {x y : ℝ} {k : ℕ} (hw : readAlg w = some (b,ts))
    (hs : s ∈ unitTerm b :: ts) (ht : t ∈ unitTerm b :: ts)
    (hx : (labelOf s).represents x) (hy : (labelOf t).represents y)
    (hk : k < deg (asRat t.2.1)) :
    let u := productLabel s t k
    let L := productLabelCost (w.length+2)
    u.2.1.length ≤ L ∧ bits u.2.1 ≤ L ∧ SummandBound L u :=
  productLabel_input hx hy (traceSummand_bound hw hs) (traceSummand_bound hw ht) hk

end PlanarHgas.BitWords
