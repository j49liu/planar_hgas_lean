import PlanarHgas.SampleEvalSize
import PlanarHgas.ResidueHeight
import PlanarHgas.SubdivisionBounds

/-!
# Bit sizes of the residue labels

The depth bound controls the dyadic centers in the final subdivision.
At a retained center the evaluation bound and the dyadic half-gap give
the bit lengths of the two rational endpoints.
-/

namespace PlanarHgas.Subdivision

open Polynomial DenseRat Newton Slp.Emit PolePrecision

def baseWidth (n τ : ℕ) := simpleBits (n^2) (residueBits n τ)

def gapWidth (n τ : ℕ) := n^2 * (baseWidth n τ + 2*n^2)

def precisionBound (n τ : ℕ) :=
  n * (τ + 2*n) + gapWidth n τ + 2 * (n * (τ + 2*n) * n) + 2 * diskBits n τ τ + 5

def depthBound (n τ : ℕ) :=
  τ + 1 + 2*(n+1)^2 + (precisionBound n τ + (n*(τ + 2*n) + 2))

def centerWidth (n τ : ℕ) := τ + 2 + depthBound n τ

def endpointWidth (n τ : ℕ) :=
  12 * evalBits n (τ+n) (centerWidth n τ) + 3 + (gapWidth n τ + 1 + 2) + 1

variable {a d : List ℤ} {n τ : ℕ}

theorem baseWidth_mono {m t : ℕ} (hm : m ≤ n) (ht : t ≤ τ) :
    baseWidth m t ≤ baseWidth n τ :=
  simpleBits_mono (Nat.pow_le_pow_left hm 2) (residueBits_mono hm ht)

theorem endpointWidth_mono {m t : ℕ} (hm : m ≤ n) (ht : t ≤ τ) :
    endpointWidth m t ≤ endpointWidth n τ := by
  have hb := baseWidth_mono hm ht
  unfold endpointWidth evalBits centerWidth depthBound precisionBound diskBits gapWidth
  gcongr

theorem coeff_le_of_bits {x : List ℤ} (h : bits x ≤ τ) (i : ℕ) :
    |(intPoly x).coeff i| ≤ (2 : ℤ)^τ :=
  (bits_bound x i).trans (pow_le_pow_right₀ (by decide) h)

theorem baseList_size (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    (hn : (intPoly d).natDegree ≤ n) (ha : bits a ≤ τ) (hd : bits d ≤ τ) :
    (baseList a d).length ≤ n^2 + 1 ∧ bits (baseList a d) ≤ baseWidth n τ := by
  constructor
  · apply (simpleList_length _).trans
    rw [(residueList_spec a d hs).2.1]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hn 2) _
  · exact (simpleList_residueList_bits hv hs (coeff_le_of_bits ha)
      (coeff_le_of_bits hd)).trans (baseWidth_mono hn le_rfl)

theorem labelGap_le (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    (hn : (intPoly d).natDegree ≤ n) (ha : bits a ≤ τ) (hd : bits d ≤ τ) :
    sepBits (residueList a d) ≤ gapWidth n τ := by
  have hb := (baseList_size hv hs hn ha hd).2
  have hm := simpleList_degree (residueList a d)
  rw [(residueList_spec a d hs).2.1] at hm
  have hm' := hm.trans (Nat.pow_le_pow_left hn 2)
  rw [sepBits, deg_asRat]
  exact (sigma0_bound _ _).trans (Nat.mul_le_mul hm'
    (Nat.add_le_add hb (Nat.mul_le_mul_left _ hm')))

theorem precision_le (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    (hn : (intPoly d).natDegree ≤ n) (ha : bits a ≤ τ) (hd : bits d ≤ τ) :
    precision a d ≤ precisionBound n τ := by
  have hgap := labelGap_le hv hs hn ha hd
  have hσ := (sigma0_bound _ _).trans
    (Nat.mul_le_mul hn (Nat.add_le_add hd (Nat.mul_le_mul_left 2 hn)))
  have hm := (Nat.sub_le (intPoly d).natDegree 1).trans hn
  rw [precision, deg_asRat]
  unfold poleBits precisionBound diskBits
  dsimp only
  gcongr

theorem depth_le (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    (hn : (intPoly d).natDegree ≤ n) (ha : bits a ≤ τ) (hd : bits d ≤ τ) :
    depth d (precision a d) ≤ depthBound n τ := by
  have hp := precision_le hv hs hn ha hd
  have hσ := (sigma0_bound _ _).trans
    (Nat.mul_le_mul hn (Nat.add_le_add hd (Nat.mul_le_mul_left 2 hn)))
  rw [depth, enlargement, accuracy, deg_asRat, depthBound]
  apply Nat.add_le_add _ (max_le (hp.trans (Nat.le_add_right _ _))
    ((Nat.add_le_add_right hσ 2).trans (Nat.le_add_left _ _)))
  gcongr

/-- Number of calls to the retention test through the final level. -/
theorem labelTestCount_le (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    (hn : (intPoly d).natDegree ≤ n) (ha : bits a ≤ τ) (hd : bits d ≤ τ) :
    testCount (keep d) (outer d) (depth d (precision a d)) ≤
      1 + depthBound n τ * (4 * (n * (2 * (2 * (n+1)^2) + 1)^2)) := by
  have hk := depth_le hv hs hn ha hd
  apply (testCount_le (outer_pos d) (keep_sound hs) _).trans
  rw [poles_card hs, Nat.ceil_natCast, enlargement, deg_asRat]
  gcongr

/-- Every candidate center and radius fits in the same size bound,
including centers that fail the retention test. -/
theorem candidate_size (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    (hn : (intPoly d).natDegree ≤ n) (ha : bits a ≤ τ) (hd : bits d ≤ τ)
    {k : ℕ} (hk : k ≤ depth d (precision a d)) {c : Point}
    (hc : c ∈ candidates (keep d) (outer d) k) :
    Sized (centerWidth n τ) c.1 ∧ Sized (centerWidth n τ) c.2 ∧
    Sized (centerWidth n τ) (halfWidth (outer d) k) := by
  have hk' := hk.trans (depth_le hv hs hn ha hd)
  obtain ⟨hx,hy,hr⟩ := candidates_fits hc
  have hR : Sized (τ+2) (outer d) := (Sized.two_pow (bits d + 1)).mono (by omega)
  have h (x : ℚ) (hfit : Fits (outer d) k x) : Sized (centerWidth n τ) x :=
    ⟨hfit.1.trans (Nat.add_le_add hR.1 hk'), hfit.2.trans (Nat.add_le_add hR.2 hk')⟩
  exact ⟨h _ hx, h _ hy, h _ hr⟩

theorem samples_size (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    (hn : (intPoly d).natDegree ≤ n) (ha : bits a ≤ τ) (hd : bits d ≤ τ)
    {c : Point} (hc : c ∈ samples d (precision a d)) :
    Sized (centerWidth n τ) c.1 ∧ Sized (centerWidth n τ) c.2 := by
  have he : c ∈ boxes (keep d) (outer d) (depth d (precision a d)) := cluster_subset _ _ hc
  rw [boxes_eq_filter] at he
  obtain ⟨hx,hy,_⟩ := candidate_size hv hs hn ha hd le_rfl (List.mem_filter.mp he).1
  exact ⟨hx,hy⟩

theorem residueTerm_size (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    (hn : (intPoly d).natDegree ≤ n) (ha : bits a ≤ τ) (hd : bits d ≤ τ)
    {c : Point} (hc : c ∈ samples d (precision a d)) :
    let t := residueTerm a d c
    Sized (endpointWidth n τ) t.2.2.1 ∧ Sized (endpointWidth n τ) t.2.2.2 := by
  obtain ⟨hx, hy⟩ := samples_size hv hs hn ha hd hc
  have he := approxIm_size hv hn (coeff_le_of_bits ha) (coeff_le_of_bits hd) hx hy
  have hgap := labelGap_le hv hs hn ha hd
  have hη : Sized (gapWidth n τ + 1) (1 / (2 : ℚ)^sepBits (residueList a d)) := by
    rw [one_div]
    exact (Sized.two_pow _).inv.mono (Nat.add_le_add_right hgap 1)
  exact ⟨he.sub (hη.div Sized.two), he.add (hη.div Sized.two)⟩

end PlanarHgas.Subdivision
