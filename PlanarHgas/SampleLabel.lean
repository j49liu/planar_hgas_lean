import PlanarHgas.PoleBoxes
import PlanarHgas.PolePrecisionInput
import PlanarHgas.DenseResidues
import PlanarHgas.DenseAlgSum
import PlanarHgas.SelectDisk

/-! Exact labels for the imaginary parts of simple residues. -/
namespace PlanarHgas.Subdivision
open Polynomial DenseRat Newton Slp.Emit PolePrecision

def approxIm (a d : List ℤ) (c : Point) : ℚ :=
  let u := term (expansion c (asRat a)) 0
  let v := term (expansion c (asRat d)) 1
  u.2 * v.1 / norm2 v - u.1 * v.2 / norm2 v

theorem approxIm_eq (a d : List ℤ) (c : Point) :
    (approxIm a d c : ℝ) = (residue (intPoly a) (intPoly d) (embed c)).im := by
  have he (p : List ℤ) (i : ℕ) :
      embed (term (expansion c (asRat p)) i) =
        (taylor (embed c) ((intPoly p).map (algebraMap ℤ ℂ))).coeff i := by
    rw [term_eq,expansion_eq,← cast_intPoly,Polynomial.map_map,← IsScalarTower.algebraMap_eq]
  have h0 := he a 0
  have h1 := he d 1
  rw [taylor_coeff_zero] at h0
  rw [taylor_coeff_one] at h1
  rw [residue,← h0,← h1,Complex.div_im,Complex.normSq_apply]
  simp only [embed_re,embed_im,approxIm,norm2,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,
    Rat.cast_add,sq]

def baseList (a d : List ℤ) := simpleList (residueList a d)

def precision (a d : List ℤ) :=
  poleBits (deg (asRat d)) (bits d) (bits a) (sepBits (residueList a d))

def residueTerm (a d : List ℤ) (c : Point) : Summand :=
  let η := 1 / (2 : ℚ)^sepBits (residueList a d)
  let t := approxIm a d c
  (1,baseList a d,t-η/2,t+η/2)

variable {a d : List ℤ}

theorem baseList_spec (a : List ℤ) (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable) :
    ((intPoly (baseList a d)).map (algebraMap ℤ ℂ)).Separable ∧
      ∀ z ∈ poles (intPoly d), ((intPoly (baseList a d)).map (algebraMap ℤ ℝ)).eval
        (residue (intPoly a) (intPoly d) z).im = 0 := by
  obtain ⟨hn,_,hr⟩ := residueList_spec a d hs
  have hp : poly (asRat (residueList a d)) ≠ 0 := by
    rw [← cast_intPoly]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℝ)).mpr hn
  refine ⟨simpleList_separable hp,fun z hz => ?_⟩
  have h := (simpleList_roots _ _).mpr (hr z hz)
  rw [IsScalarTower.algebraMap_eq ℤ ℝ ℂ,← Polynomial.map_map,eval_map] at h
  let t := (residue (intPoly a) (intPoly d) z).im
  change eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ t) _ = 0 at h
  rw [eval₂_at_apply,map_eq_zero_iff _ (algebraMap ℝ ℂ).injective] at h
  exact h

/-- The computed label identifies the exact value at the corresponding pole.
The approximation also selects the correct half-plane. -/
theorem residueTerm_spec (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    {z : ℂ} (hz : z ∈ poles (intPoly d)) {c : Point}
    (hc : ‖embed c-z‖ < 1/(2:ℝ)^precision a d) :
    (0 < c.2 ↔ 0 < z.im) ∧ (labelOf (residueTerm a d c)).represents
      (residue (intPoly a) (intPoly d) z).im := by
  have hg : (intPoly a).natDegree ≤ (intPoly d).natDegree := by
    change (intPoly a = 0 ∨ (intPoly a).natDegree + 2 ≤ (intPoly d).natDegree) ∧ _ at hv
    rcases hv.1 with h|h
    · rw [h,natDegree_zero]; exact Nat.zero_le _
    · omega
  have hd := (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℂ)).mp hs.ne_zero
  have hi := poles_nonreal hd hv.2 hz
  have hw : RationalPair (embed c) := ⟨c.1,c.2,rfl,rfl⟩
  obtain ⟨hb,hr⟩ := baseList_spec a hs
  simp only [precision,sepBits,deg_asRat] at hc
  obtain ⟨hpos,t,ht,hl⟩ := label_of_approx hs hg (bits_bound d) (bits_bound a)
    hz hi hb (bits_bound _) (hr _ hz) hw hc
  rw [embed_im,Rat.cast_pos] at hpos
  have he : approxIm a d c = t := Rat.cast_injective (α := ℝ) ((approxIm_eq a d c).trans ht)
  refine ⟨hpos,?_⟩
  simp only [residueTerm,labelOf,he,sepBits,deg_asRat]
  exact hl

end PlanarHgas.Subdivision
