import PlanarHgas.Counting
import PlanarHgas.Energy
import PlanarHgas.Ray
import PlanarHgas.Even
import PlanarHgas.Widths
import PlanarHgas.Digits
import PlanarHgas.Squares
import PlanarHgas.GasFamily

/-! The two majority constructions for GAS and Lyapunov stability and
the even-degree obstruction to GAS. -/

namespace PlanarHgas

/-- For nonzero determinant, its sign decides Lyapunov stability of the
field from the reduction, in both parities of the degree. -/
theorem stable_iff_det_pos (k : ℕ) {u v : ℝ} (hne : v - u ^ 2 ≠ 0) :
    Stable (first k u v) (second k u) ↔ 0 < v - u ^ 2 := by
  constructor
  · intro hs
    exact (lt_or_gt_of_ne hne).resolve_left (fun h => unstable_of_neg k h hs)
  · exact stable_of_pos k

/-- The explicit integer construction detects the strict complement of a
threshold by stability of a real homogeneous field of degree d+1.
The spacing k and shift m can be specialized to the values in the paper. -/
theorem threshold_stability (d m : ℕ) {n k t : ℕ} {w : ℕ → ℕ}
    (hn : 0 < n) (hk : 0 < k) (ht : 0 < t) (hw : ∀ i ∈ Finset.Icc 1 n, w i ≤ 1) :
    let a := Counting.a n k w
    let b := Counting.b n k t w
    let e := Counting.e n k
    let u : ℝ := shiftedU m a e
    let v : ℝ := shiftedV m a b e
    Stable (first d u v) (second d u) ↔ (∑ i ∈ Finset.Icc 1 n, w i) < t := by
  obtain ⟨hnz, _, hpos⟩ := Counting.determinant m hn hk ht hw
  dsimp only
  unfold shiftedDet at hnz hpos
  refine (stable_iff_det_pos d ?_).trans ?_
  · exact_mod_cast hnz
  · exact_mod_cast hpos

/-- The parameters used in §9, including the one-bit case. -/
def spacing (n : ℕ) := max 2 (n.log2 + 1)

theorem spacing_bound (n : ℕ) : n < 2 ^ spacing n :=
  Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

/-- The threshold is the ceiling of n/2. In particular, an exact tie
counts as a majority, so the corresponding field is unstable. -/
theorem majority_stability (d : ℕ) {n : ℕ} {w : ℕ → ℕ}
    (hn : 0 < n) (hw : ∀ i ∈ Finset.Icc 1 n, w i ≤ 1) :
    let k := spacing n
    let m := 2 * k * sigma n n + 2
    let a := Counting.a n k w
    let b := Counting.b n k ((n + 1) / 2) w
    let e := Counting.e n k
    let u : ℝ := shiftedU m a e
    let v : ℝ := shiftedV m a b e
    Stable (first d u v) (second d u) ↔ 2 * (∑ i ∈ Finset.Icc 1 n, w i) < n := by
  let m := 2 * spacing n * sigma n n + 2
  have hk : 0 < spacing n := by unfold spacing; omega
  have h := threshold_stability d m (t := (n + 1) / 2) hn hk (by omega) hw
  exact h.trans (by omega)

/-- In even degree, a stable homogeneous field with a continuous angular
form vanishes along an entire line. In particular, the origin is not isolated. -/
theorem equilibriumLine_of_even_stable {k : ℕ} {P Q : ℝ → ℝ → ℝ}
    (hEven : Even (k + 1))
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hK : Continuous (fun z : ℝ × ℝ => z.1 * Q z.1 z.2 - z.2 * P z.1 z.2))
    (hs : Stable P Q) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ s : ℝ, P (s * a) (s * b) = 0 ∧ Q (s * a) (s * b) = 0 := by
  apply equilibriumLine_of_even_noExpandingRay hEven hP hQ hK
  intro a b c hc hne hp hq
  refine not_stable_of_ray k hc hne ?_ ?_ hs
  · intro s _
    rw [hP, hp]
    ring
  · intro s _
    rw [hQ, hq]
    ring

/-- Corollary 3.3 for the coefficient representation in Definition 2.2. -/
theorem dense_even_not_gas {d : ℕ} (hd : 0 < d) (he : Even d) (a b : Fin (d+1) → ℝ) :
    ¬ GAS (field (dense d a) (dense d b)) := by
  cases d with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | succ k =>
    intro gas
    have hv : ContDiff ℝ 1 (field (dense _ a) (dense _ b)) :=
      (dense_smooth _ a).prodMk (dense_smooth _ b)
    obtain ⟨x, y, hn, hz⟩ := equilibriumLine_of_even_stable he
      (dense_homogeneous _ a) (dense_homogeneous _ b)
      ((continuous_fst.mul (dense_smooth _ b).continuous).sub
        (continuous_snd.mul (dense_smooth _ a).continuous))
      ((stable_iff_lyapunov hv).mpr gas.1)
    have hne : (x,y) ≠ (0 : Plane) :=
      fun h => hn.elim (fun hx => hx (congrArg Prod.fst h)) (fun hy => hy (congrArg Prod.snd h))
    apply not_gas_of_equilibrium hv hne _ gas
    have hh := hz 1
    simp only [one_mul] at hh
    exact Prod.ext hh.1 hh.2

/-- Theorem 5.4, correctness of the actual majority map in odd degree 2d+1. -/
theorem majority_gas (d : ℕ) {n : ℕ} {w : ℕ → ℕ}
    (hn : 0 < n) (hw : ∀ i ∈ Finset.Icc 1 n, w i ≤ 1) :
    let k := n.log2 + 1
    let a : ℝ := Counting.a n k w
    let b : ℝ := Counting.b n k ((n + 1)/2) w
    let e : ℝ := Counting.e n k
    GAS (field (fun x y => gasFactor d x y * (-a * x + b * y))
      (fun x y => gasFactor d x y * (x - e * y))) ↔ n ≤ 2 * ∑ i ∈ Finset.Icc 1 n, w i := by
  have h := threshold_gas d (k := n.log2+1) (t := (n + 1)/2) hn (by omega) (by omega) hw
  exact h.trans (by omega)

/-- The same equivalence as majority_stability for maximal solutions
in Euclidean norm, including the tie convention of Section 5. -/
theorem majority_lyapunov (d : ℕ) {n : ℕ} {w : ℕ → ℕ}
    (hn : 0 < n) (hw : ∀ i ∈ Finset.Icc 1 n, w i ≤ 1) :
    let k := spacing n
    let m := 2 * k * sigma n n + 2
    let a := Counting.a n k w
    let b := Counting.b n k ((n + 1) / 2) w
    let e := Counting.e n k
    let u : ℝ := shiftedU m a e
    let v : ℝ := shiftedV m a b e
    Lyapunov (field (first d u v) (second d u)) ↔ 2 * (∑ i ∈ Finset.Icc 1 n, w i) < n := by
  intro k m a b e u v
  have hs : ContDiff ℝ 1 (field (first d u v) (second d u)) := by
    unfold field first second
    fun_prop
  exact (stable_iff_lyapunov hs).symm.trans (majority_stability d hn hw)

end PlanarHgas
