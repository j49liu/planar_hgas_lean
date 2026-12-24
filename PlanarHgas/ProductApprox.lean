import PlanarHgas.SelectDisk
import PlanarHgas.DenseAlgSum
import PlanarHgas.PolePrecisionBounds

/-! Bisection precision for one product of two labelled roots. -/
namespace PlanarHgas.DenseRat
open Polynomial

def coarse (t : Summand) := widthBits t.2.2.1 t.2.2.2

def approx (t : Summand) (b : ℕ) : ℚ :=
  (bisectLabel t.2.1 t.2.2.1 t.2.2.2 (coarse t + b)).1

theorem approx_spec {t : Summand} {x : ℝ} (h : (labelOf t).represents x) (b : ℕ) :
    |(approx t b : ℝ) - x| < 1 / (2:ℝ)^b := by
  obtain ⟨_,a,l,r⟩ := t
  let k := widthBits l r + b
  have hx := (bisectLabel_spec (a := a) (l := l) (r := r) h k).1
  have hw := congrArg (fun q : ℚ => (q:ℝ)) (bisectLabel_width a l r k)
  push_cast at hw
  change |((bisectLabel a l r k).1 : ℝ) - x| < _
  rw [abs_of_neg (sub_neg.mpr hx.1), neg_sub]
  refine lt_of_lt_of_le (b := ((bisectLabel a l r k).2 : ℝ) - (bisectLabel a l r k).1) ?_ ?_
  · gcongr; exact hx.2
  rw [hw]
  unfold k
  rw [pow_add]
  have hb := widthBits_bound l r
  field_simp
  exact hb

theorem coarse_bound {t : Summand} {x : ℝ} (h : (labelOf t).represents x) :
    |x| ≤ (2:ℝ)^coarse t := by
  obtain ⟨_,a,l,r⟩ := t
  have hb (q : ℚ) : |(q : ℝ)| ≤ 2^q.num.natAbs.size := by
    rw [Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den)]
    refine (div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)).trans ?_
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast (Nat.lt_size_self _).le
  change |x| ≤ (2:ℝ)^widthBits l r
  have hl := (hb l).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show l.num.natAbs.size ≤ widthBits l r by unfold widthBits; omega))
  have hr := (hb r).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show r.num.natAbs.size ≤ widthBits l r by unfold widthBits; omega))
  exact abs_le.mpr ⟨(abs_le.mp hl).1.trans h.1.1.le,h.1.2.le.trans (abs_le.mp hr).2⟩

private theorem pair_error {x y u v M e : ℝ} (k : ℕ) (hm : 1 ≤ M) (he : 0 < e)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hv : |v| ≤ M)
    (hux : |u-x| ≤ e) (hvy : |v-y| ≤ e) :
    |u*v^k - x*y^k| ≤ e * (k+1 : ℝ) * M^(k+1) := by
  have hm0 : 0 ≤ M := zero_le_one.trans hm
  have ht : |v^k-y^k| ≤ e * k * M^(k-1) := by
    refine (abs_pow_sub_pow_le ..).trans ?_
    gcongr
    exact max_le hv hy
  rw [show u*v^k-x*y^k = (u-x)*v^k + x*(v^k-y^k) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_pow,abs_mul]
  have hw : |u-x| * |v|^k ≤ e * M^(k+1) := by
    exact mul_le_mul hux ((pow_le_pow_left₀ (abs_nonneg v) hv k).trans
      (pow_le_pow_right₀ hm (Nat.le_succ k))) (by positivity) he.le
  have hz : |x| * |v^k-y^k| ≤ e * k * M^(k+1) := by
    calc
      _ ≤ M * (e * k * M^(k-1)) := by gcongr
      _ = e * k * M^(k-1+1) := by rw [pow_succ]; ring
      _ ≤ e * k * M^(k+1) := by gcongr; omega
  linarith

def pairBitsNeeded (s t : Summand) (k b : ℕ) :=
  b + 2 + (k+1) + (max (coarse s) (coarse t) + 1)*(k+1)

def pairMid (s t : Summand) (k b : ℕ) :=
  let n := pairBitsNeeded s t k b
  approx s n * approx t n ^ k

theorem pairMid_error {s t : Summand} {x y : ℝ} (hx : (labelOf s).represents x)
    (hy : (labelOf t).represents y) (k b : ℕ) :
    |(pairMid s t k b : ℝ) - x*y^k| < (1 / (2:ℝ)^b)/4 := by
  let n := pairBitsNeeded s t k b
  let m := max (coarse s) (coarse t)
  let M := (2:ℝ)^(m+1)
  have hux := (approx_spec hx n).le
  have hvy := (approx_spec hy n).le
  have hx' : |x| ≤ M := (coarse_bound hx).trans
    (pow_le_pow_right₀ (by norm_num) (by unfold m; omega))
  have hy' : |y| ≤ 2^m := (coarse_bound hy).trans
    (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  have hv : |(approx t n : ℝ)| ≤ M := by
    have he : 1/(2:ℝ)^n ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    unfold M
    rw [pow_succ]
    linarith [abs_sub_abs_le_abs_sub (approx t n : ℝ) y, one_le_pow₀
      (show (1:ℝ) ≤ 2 by norm_num) (n := m)]
  unfold pairMid
  push_cast
  refine lt_of_le_of_lt (pair_error k (one_le_pow₀ (by norm_num)) (by positivity) hx'
    (hy'.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))) hv hux hvy) ?_
  have h : (k:ℝ)+1 < 2^(k+1) := by exact_mod_cast (Nat.lt_two_pow_self (n := k+1))
  change 1 / (2:ℝ)^(b+2+(k+1)+(m+1)*(k+1)) * (k+1:ℝ) * M^(k+1) < _
  rw [pow_add,pow_mul,pow_add _ (b+2),pow_add _ b 2]
  unfold M
  field_simp
  linarith

end PlanarHgas.DenseRat
