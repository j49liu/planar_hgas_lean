import PlanarHgas.LatticeLoop
import PlanarHgas.RelationLattice
import PlanarHgas.RelationWeights

/-! Bounds for the polynomial returned by lattice reduction. -/
namespace PlanarHgas.TraceTest
open DenseRat Lattice Polynomial

variable {s : Summand} {x : ℝ} {d b t : ℕ}

def candidate (s : Summand) (d b : ℕ) : Fin (d+1) → ℤ :=
  decode (short (rows (weights s d b)) (2 * weightBits s d b + 1))

theorem candidate_spec (hx : (labelOf s).represents x) (d b : ℕ) :
    let w := weights s d b
    candidate s d b ≠ 0 ∧
      ∀ c, c ≠ 0 → sqLen (code w (candidate s d b)) ≤ (2:ℚ)^(d+1) * sqLen (code w c) := by
  intro w
  obtain ⟨hm,hn,hs⟩ := short_spec (rows_ne_nil w) (rows_integral w) (rows_independent w)
    (rows_bound w (weights_bound hx d b))
  rw [rows_length] at hs
  unfold candidate
  rw [← code_ne_zero_iff w,code_decode w _ hm]
  refine ⟨hn,fun c hc => ?_⟩
  exact hs _ (code_mem w c) ((code_ne_zero_iff w c).mpr hc)

private theorem small_int {z : ℤ} (hz : (z : ℚ)^2 ≤ 2^t) : |z| ≤ (2:ℤ)^t := by
  have h : (1 : ℚ) ≤ 2^t := one_le_pow₀ (by decide)
  have he : |(z:ℚ)| ≤ 2^t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact hz.trans (le_self_pow₀ h (by decide))
  exact_mod_cast he

theorem small_coeff {w c : Fin (d+1) → ℤ} (hb : sqLen (code w c) ≤ (2:ℚ)^t) :
    (∀ i, |c i| ≤ (2:ℤ)^t) ∧ |∑ i, c i * w i| ≤ (2:ℤ)^t := by
  rw [sqLen_code] at hb
  constructor
  · intro i
    apply small_int
    refine (Finset.single_le_sum (f := fun j => (c j:ℚ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ?_
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hb
  · exact small_int ((le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans hb)

theorem code_bound {n : ℕ} (hx : (labelOf s).represents x) (hd : d ≤ n) (b : ℕ)
    {c : Fin (d+1) → ℤ} (hc : ∀ i, |c i| ≤ (2 : ℤ)^t)
    (he : ((intPoly (List.ofFn c)).map (algebraMap ℤ ℝ)).eval x = 0) :
    sqLen (code (weights s d b) c) ≤ (2:ℚ)^(2*(n+t)+1) := by
  let w := weights s d b
  have hn : d + 1 ≤ 2^n := (Nat.succ_le_succ hd).trans Nat.lt_two_pow_self
  have hg : |(↑(∑ i, c i * w i) : ℚ)| ≤ 2^(n+t) := by
    have ht := weights_total_error hx b c hc
    rw [he,mul_zero,sub_zero] at ht
    have hg' : |(↑(∑ i, c i * w i) : ℝ)| ≤ 2^(n+t) := by
      rw [pow_add]
      exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))
    exact_mod_cast hg'
  have hh : ∑ i, (c i:ℚ)^2 ≤ (2^(n+t))^2 := by
    calc
      _ ≤ ∑ _i : Fin (d+1), ((2:ℚ)^t)^2 := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hc i) _
      _ = ((d:ℚ)+1) * (2^t)^2 := by simp
      _ ≤ ((2:ℚ)^n)^2 * (2^t)^2 := by
        have hh : (d:ℚ)+1 ≤ 2^n := by exact_mod_cast hn
        exact mul_le_mul_of_nonneg_right (hh.trans (le_self_pow₀
          (one_le_pow₀ (by norm_num)) (by decide))) (by positivity)
      _ = _ := by rw [pow_add,mul_pow]
  have hg' := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hg'
  rw [sqLen_code,pow_succ (2:ℚ),mul_comm 2 (n+t),pow_mul]
  change (∑ i, (c i:ℚ)^2) + (↑(∑ i, c i * w i) : ℚ)^2 ≤ _
  linarith

/-- A true relation of degree at most d and height 2^t forces the
computed candidate to pass this squared-norm test. -/
def testBits (n t : ℕ) := (n+1) + (2*(n+t)+1)

theorem candidate_bound {n : ℕ} (hx : (labelOf s).represents x) (hd : d ≤ n) (b : ℕ)
    {c : Fin (d+1) → ℤ} (hne : c ≠ 0) (hc : ∀ i, |c i| ≤ (2 : ℤ)^t)
    (he : ((intPoly (List.ofFn c)).map (algebraMap ℤ ℝ)).eval x = 0) :
    sqLen (code (weights s d b) (candidate s d b)) ≤ (2:ℚ)^testBits n t := by
  rw [testBits,pow_add]
  exact ((candidate_spec hx d b).2 c hne).trans (mul_le_mul
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hd))
    (code_bound hx hd b hc he) (sqLen_nonneg _) (by positivity))

end PlanarHgas.TraceTest
