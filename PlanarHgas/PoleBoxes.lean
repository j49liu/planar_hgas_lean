import PlanarHgas.Cluster
import PlanarHgas.Subdivision
import PlanarHgas.TaylorSeries
import PlanarHgas.EmitDense

/-! Approximation of all roots of a square-free integer polynomial by
Gaussian rationals. Each level uses only the boxes retained on the
previous level. No ordering of the complex roots is assumed. -/
namespace PlanarHgas.Subdivision
open Polynomial DenseRat Newton Slp.Emit

variable {a : List ℤ}

def enlargement (a : List ℤ) := 2 * (deg (asRat a) + 1)^2

def outer (a : List ℤ) : ℚ := 2^(bits a + 1)

theorem outer_pos (a : List ℤ) : 0 < outer a := by unfold outer; positivity

theorem outer_bound (hs : ((intPoly a).map (algebraMap ℤ ℂ)).Separable) :
    ∀ z ∈ poles (intPoly a), |z.re| ≤ (outer a : ℝ) ∧ |z.im| ≤ (outer a : ℝ) := by
  intro z hz
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hl : 1 ≤ ‖((intPoly a).map (algebraMap ℤ ℂ)).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective hi]
    change 1 ≤ ‖((intPoly a).leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr
      ((Polynomial.map_ne_zero_iff hi).mp hs.ne_zero))
  have hm := root_size hs.ne_zero hl (coeff_size (bits_bound a)) (Multiset.mem_toFinset.mp hz)
  have h : ‖z‖ ≤ (outer a : ℝ) := by
    unfold outer
    push_cast
    rw [pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := bits a)]
  exact ⟨(Complex.abs_re_le_norm _).trans h,(Complex.abs_im_le_norm _).trans h⟩

theorem keep_complete (a : List ℤ) (c : Point) (r : ℚ) (hr : 0 < r)
    (h : ∃ z ∈ poles (intPoly a), ‖z - embed c‖ ≤ 2 * (r:ℝ)) : keep a c r = true := by
  obtain ⟨z,hz,hd⟩ := h
  have hz' := Multiset.mem_toFinset.mp hz
  rw [keep_spec a c hr]
  apply disk_test _ (isRoot_of_mem_roots hz') hd
  refine lt_of_lt_of_le (Multiset.card_pos.mpr ?_) (card_roots' (p := (intPoly a).map (algebraMap ℤ ℂ)))
  intro hz0
  rw [hz0] at hz'
  exact Multiset.notMem_zero z hz'

theorem keep_sound (hs : ((intPoly a).map (algebraMap ℤ ℂ)).Separable)
    (c : Point) (r : ℚ) (hr : 0 < r) (h : keep a c r = true) :
    ∃ z ∈ poles (intPoly a), ‖z-embed c‖ < (enlargement a : ℝ) * r := by
  rw [keep_spec a c hr] at h
  obtain ⟨z,hz,hd⟩ := test_disk (by positivity) h
  refine ⟨z,Multiset.mem_toFinset.mpr ((mem_roots hs.ne_zero).mpr hz),hd.trans_le ?_⟩
  rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
    enlargement,deg_asRat]
  push_cast
  have : (0:ℝ) < r := by exact_mod_cast hr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (intPoly a).natDegree) this.le]

theorem boxes_bound (hs : ((intPoly a).map (algebraMap ℤ ℂ)).Separable) (k : ℕ) :
    (boxes (keep a) (outer a) k).length ≤
      (intPoly a).natDegree * (2 * enlargement a + 1)^2 := by
  simpa only [Nat.ceil_natCast,poles_card hs] using
    boxes_length (outer_pos a) (keep_sound hs) k

def accuracy (a : List ℤ) (b : ℕ) := max b (sigma0 (deg (asRat a)) (bits a) + 2)
def tolerance (a : List ℤ) (b : ℕ) : ℚ := 1 / 2^accuracy a b
def depth (a : List ℤ) (b : ℕ) := bits a + 1 + enlargement a + accuracy a b
def samples (a : List ℤ) (b : ℕ) :=
  cluster (tolerance a b) (boxes (keep a) (outer a) (depth a b))

theorem depth_spec (a : List ℤ) (b : ℕ) :
    (enlargement a : ℝ) * halfWidth (outer a) (depth a b) < (tolerance a b : ℝ) := by
  unfold halfWidth depth tolerance outer
  push_cast
  rw [pow_add _ _ (accuracy a b),pow_add _ _ (enlargement a)]
  have h : (enlargement a : ℝ) < 2 ^ enlargement a := by exact_mod_cast Nat.lt_two_pow_self
  field_simp
  exact h

theorem samples_spec (hs : ((intPoly a).map (algebraMap ℤ ℂ)).Separable) (b : ℕ) :
    ∃ E : Fin (samples a b).length ≃ ↥(poles (intPoly a)),
      ∀ i, ‖embed ((samples a b).get i) - (E i : ℂ)‖ < 1 / (2:ℝ)^b := by
  have he : 0 < tolerance a b := by unfold tolerance; positivity
  have hn : 2 ≤ (enlargement a : ℝ) := by
    unfold enlargement
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (deg (asRat a))]
  have hs' : ∀ z ∈ poles (intPoly a), ∀ w ∈ poles (intPoly a), z ≠ w →
      4 * (tolerance a b : ℝ) ≤ ‖z-w‖ := by
    intro z hz w hw hne
    refine le_trans ?_ (root_separation hs (bits_bound a) z hz w hw hne).le
    unfold tolerance accuracy
    rw [deg_asRat]
    push_cast
    rw [← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul, mul_comm]
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_right b _))
    rw [pow_add]
    norm_num
  have hnear := boxes_near (outer_pos a) (keep_sound hs) (depth a b)
  have hcover := boxes_cover (outer_pos a) (outer_bound hs) (keep_complete a) (depth a b)
  have hd := depth_spec a b
  have hsmall := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hn
    (show (0:ℝ) ≤ halfWidth (outer a) (depth a b) by
      exact_mod_cast (halfWidth_pos (outer_pos a) (depth a b)).le)) hd
  obtain ⟨E,hE⟩ := cluster_equiv he hs'
    (cs := boxes (keep a) (outer a) (depth a b))
    (fun c hc => by
      obtain ⟨z,hz,h⟩ := hnear c hc
      exact ⟨z,hz,h.trans hd⟩)
    (fun z hz => by
      obtain ⟨c,hc,h⟩ := hcover z hz
      exact ⟨c,hc,h.trans_lt hsmall⟩)
  refine ⟨E,fun i => (hE i).trans_le ?_⟩
  unfold tolerance accuracy
  push_cast
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))

end PlanarHgas.Subdivision
