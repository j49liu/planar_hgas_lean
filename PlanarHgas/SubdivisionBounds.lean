import PlanarHgas.Subdivision
import Mathlib.Data.Nat.Size

/-! Bounds on the number of calls to the retention test and the bit
lengths of all rational inputs to these calls. -/

namespace PlanarHgas.Subdivision

/-- The input list of the filter at depth k. -/
def candidates (keep : Point → ℚ → Bool) (R : ℚ) : ℕ → List Point
  | 0 => [(0,0)]
  | k+1 => (boxes keep R k).flatMap (children (halfWidth R (k+1)))

theorem boxes_eq_filter (keep : Point → ℚ → Bool) (R : ℚ) (k : ℕ) :
    boxes keep R k = (candidates keep R k).filter (fun c => keep c (halfWidth R k)) := by
  cases k with
  | zero => rw [boxes,candidates,halfWidth_zero]
  | succ k => rfl

theorem candidates_length (keep : Point → ℚ → Bool) (R : ℚ) (k : ℕ) :
    (candidates keep R (k+1)).length = 4 * (boxes keep R k).length := by
  rw [candidates]
  induction boxes keep R k with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ]
    rw [show (children _ c).length = 4 by rfl, add_comm]

/-- Each filter applies the retention test once per candidate. -/
def testCount (keep : Point → ℚ → Bool) (R : ℚ) : ℕ → ℕ
  | 0 => (candidates keep R 0).length
  | k+1 => testCount keep R k + (candidates keep R (k+1)).length

variable {keep : Point → ℚ → Bool} {R : ℚ} {S : Finset ℂ} {K : ℝ}

theorem testCount_le (hR : 0 < R)
    (hs : ∀ c (r : ℚ), 0 < r → keep c r = true → ∃ z ∈ S, ‖z - embed c‖ < K * (r : ℝ))
    (k : ℕ) : testCount keep R k ≤ 1 + k * (4 * (S.card * (2 * ⌈K⌉₊ + 1)^2)) := by
  induction k with
  | zero => simp [testCount, candidates]
  | succ k ih =>
    rw [testCount, candidates_length, Nat.succ_mul k, ← add_assoc]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (boxes_length hR hs k))

def OnGrid (R : ℚ) (k : ℕ) (x : ℚ) : Prop :=
  ∃ m : ℤ, m.natAbs < 2^k ∧ x = (m : ℚ) * halfWidth R k

private theorem OnGrid.step {k : ℕ} {x : ℚ} (hx : OnGrid R k x) :
    OnGrid R (k+1) (x - halfWidth R (k+1)) ∧
    OnGrid R (k+1) (x + halfWidth R (k+1)) := by
  obtain ⟨m,hm,rfl⟩ := hx
  refine ⟨⟨2*m-1, ?_, ?_⟩, ⟨2*m+1, ?_, ?_⟩⟩
  · rw [pow_succ]; omega
  · rw [halfWidth_succ]; push_cast; ring
  · rw [pow_succ]; omega
  · rw [halfWidth_succ]; push_cast; ring

theorem candidates_grid {k : ℕ} {c : Point} (hc : c ∈ candidates keep R k) :
    OnGrid R k c.1 ∧ OnGrid R k c.2 := by
  induction k generalizing c with
  | zero =>
    simp [candidates] at hc
    subst c
    have hz : OnGrid R 0 0 := ⟨0,by decide,by simp⟩
    exact ⟨hz,hz⟩
  | succ k ih =>
    rw [candidates] at hc
    obtain ⟨a,ha,hd⟩ := List.mem_flatMap.mp hc
    rw [boxes_eq_filter] at ha
    obtain ⟨hx,hy⟩ := ih (List.mem_filter.mp ha).1
    obtain ⟨hx₁,hx₂⟩ := hx.step
    obtain ⟨hy₁,hy₂⟩ := hy.step
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨hx₁,hy₁⟩
    · exact ⟨hx₁,hy₂⟩
    · exact ⟨hx₂,hy₁⟩
    · exact ⟨hx₂,hy₂⟩

def Fits (R : ℚ) (k : ℕ) (x : ℚ) : Prop :=
  x.num.natAbs.size ≤ R.num.natAbs.size + k ∧ x.den.size ≤ R.den.size + k

private theorem multiple_fits (R : ℚ) {k : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2^k) :
    Fits R k ((m : ℚ) * halfWidth R k) := by
  let a := R.num * m
  let b : ℤ := ↑(R.den * 2^k : ℕ)
  have hb : b ≠ 0 := by
    have := R.den_pos
    unfold b
    positivity
  have he : (m : ℚ) * halfWidth R k = Rat.divInt a b := by
    rw [Rat.divInt_eq_div, halfWidth]
    unfold a b
    push_cast
    rw [← div_div, mul_div_right_comm, Rat.num_div_den]
    ring
  rw [he, Fits, Rat.num_divInt, Rat.den_divInt, if_neg hb]
  constructor
  · have h := Int.natAbs_ediv_le_natAbs (b.sign * a) (b.gcd a)
    rw [Int.natAbs_mul, Int.natAbs_sign, if_neg hb, one_mul] at h
    apply Nat.size_le.mpr
    apply h.trans_lt
    rw [pow_add]
    unfold a
    rw [Int.natAbs_mul]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) hm (by positivity)
  · apply Nat.size_le.mpr
    apply (Nat.div_le_self _ _).trans_lt
    unfold b
    rw [Int.natAbs_natCast, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) le_rfl (by positivity)

theorem halfWidth_fits (R : ℚ) (k : ℕ) : Fits R k (halfWidth R k) := by
  simpa using multiple_fits R (k := k) (m := 1) (by simp; exact Nat.one_le_pow _ _ (by decide))

theorem OnGrid.fits {k : ℕ} {x : ℚ} (hx : OnGrid R k x) : Fits R k x := by
  obtain ⟨m, hm, rfl⟩ := hx
  exact multiple_fits R hm.le

/-- Every argument supplied to the test at depth k has at most k extra
magnitude bits in each numerator and denominator compared to R. -/
theorem candidates_fits {k : ℕ} {c : Point} (hc : c ∈ candidates keep R k) :
    Fits R k c.1 ∧ Fits R k c.2 ∧ Fits R k (halfWidth R k) := by
  obtain ⟨hx,hy⟩ := candidates_grid hc
  exact ⟨hx.fits,hy.fits,halfWidth_fits _ _⟩

end PlanarHgas.Subdivision
