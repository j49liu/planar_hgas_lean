import PlanarHgas.LatticeLoop

/-! Bounds at every intermediate lattice basis. The exchange budget
need not have been exhausted, and no lower bound on the potential is
needed for the length, integrality or norm estimates. -/

namespace PlanarHgas.Lattice

variable {m b : ℕ} {xs ys : List (Vec m)}

theorem run_preserves (k : ℕ) (xs : List (Vec m)) :
    (run k xs).length = xs.length ∧ lattice (run k xs) = lattice xs ∧
      gram (run k xs) = gram xs := by
  induction k generalizing xs with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    rw [run]
    cases he : step xs with
    | none => exact ⟨rfl,rfl,rfl⟩
    | some zs =>
      obtain ⟨hn,hl,hg,_⟩ := step_spec he
      obtain ⟨hn',hl',hg'⟩ := ih zs
      exact ⟨hn'.trans hn,hl'.trans hl,hg'.trans hg⟩

@[simp] theorem run_length (k : ℕ) (xs : List (Vec m)) : (run k xs).length = xs.length :=
  (run_preserves k xs).1

theorem run_integral (hi : ∀ x ∈ xs, Integral x) (k : ℕ) : ∀ y ∈ run k xs, Integral y :=
  integral_of_lattice_eq hi (run_preserves k xs).2.1

/-- A single exchange changes just one vector. Rounding adds at most
one quarter of the original bound per preceding vector. -/
theorem step_norm_bound {B : ℚ} (hB : 0 ≤ B) (hb : ∀ x ∈ xs, sqLen x ≤ B)
    (hs : step xs = some ys) :
    ∀ y ∈ ys, sqLen y ≤ B * (1 + (xs.length : ℚ)/4) := by
  obtain ⟨p,x,y,t,rfl,rfl,_⟩ := step_decomp hs
  have h : ∀ z ∈ y :: (p ++ [x]), sqLen z ≤ B := by
    intro z hz
    apply hb
    simp only [List.mem_cons,List.mem_append] at hz ⊢
    tauto
  have hle : ((p ++ [x]).length : ℚ) ≤ (p ++ x :: y :: t).length := by
    exact_mod_cast (show (p ++ [x]).length ≤ (p ++ x :: y :: t).length by simp)
  intro z hz
  by_cases he : z = replace p x y
  · rw [he,replace]
    exact (shorten_input_bound h).trans (by
      linarith only [mul_le_mul_of_nonneg_right hle hB])
  have hz' : z ∈ p ++ x :: y :: t := by
    simp only [List.mem_cons,List.mem_append] at hz ⊢
    tauto
  exact (hb z hz').trans (le_mul_of_one_le_right hB (le_add_of_nonneg_right (by positivity)))

theorem run_norm_bound {B : ℚ} (hB : 0 ≤ B) (hb : ∀ x ∈ xs, sqLen x ≤ B) (k : ℕ) :
    ∀ y ∈ run k xs, sqLen y ≤ B * (1 + (xs.length : ℚ)/4)^k := by
  induction k generalizing xs B with
  | zero => simpa [run] using hb
  | succ k ih =>
    rw [run]
    cases he : step xs with
    | none =>
      intro y hy
      exact (hb y hy).trans (le_mul_of_one_le_right hB
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
    | some zs =>
      intro y hy
      have h := ih (by positivity) (step_norm_bound hB hb he) y hy
      rw [(step_spec he).1, mul_assoc, ← pow_succ'] at h
      exact h

/-- For a basis of n rows this costs at most n extra magnitude bits
in the squared norm per iteration. -/
theorem run_bound (hb : ∀ x ∈ xs, sqLen x ≤ (2 : ℚ)^b) (k : ℕ) :
    ∀ y ∈ run k xs, sqLen y ≤ (2 : ℚ)^(b + xs.length * k) := by
  intro y hy
  have hn : (xs.length : ℚ) + 1 ≤ (2 : ℚ)^xs.length := by
    exact_mod_cast Nat.lt_two_pow_self (n := xs.length)
  have he : 1 + (xs.length : ℚ)/4 ≤ (2 : ℚ)^xs.length := by
    linarith [Nat.cast_nonneg (α := ℚ) xs.length]
  rw [pow_add,pow_mul]
  exact (run_norm_bound (by positivity) hb k y hy).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he k) (by positivity))

/-- One exponent bound covers the entire computation of short. -/
def loopBits (n b : ℕ) := b + n * budget n b

theorem run_budget_bound (hb : ∀ x ∈ xs, sqLen x ≤ (2 : ℚ)^b)
    {k : ℕ} (hk : k ≤ budget xs.length b) :
    ∀ y ∈ run k xs, sqLen y ≤ (2 : ℚ)^loopBits xs.length b := by
  intro y hy
  exact (run_bound hb k y hy).trans (pow_le_pow_right₀ (by norm_num)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _))

theorem short_bound (hb : ∀ x ∈ xs, sqLen x ≤ (2 : ℚ)^b) :
    sqLen (short xs b) ≤ (2 : ℚ)^loopBits xs.length b := by
  have hh := run_budget_bound hb (k := budget xs.length b) le_rfl
  unfold short
  generalize run (budget xs.length b) xs = zs at hh ⊢
  cases zs with
  | nil =>
    change sqLen (0 : Vec m) ≤ _
    rw [sqLen_eq_zero.mpr rfl]
    positivity
  | cons z zs => exact hh z List.mem_cons_self

theorem short_integral (hi : ∀ x ∈ xs, Integral x) (b : ℕ) : Integral (short xs b) := by
  have h := run_integral hi (budget xs.length b)
  unfold short
  generalize run (budget xs.length b) xs = zs at h ⊢
  cases zs with
  | nil =>
    change Integral (0 : Vec m)
    exact fun i => ⟨0,by simp⟩
  | cons z zs => exact h z List.mem_cons_self

/-- Every stored basis coordinate is an integer of bounded magnitude. -/
theorem run_coordinates (hi : ∀ x ∈ xs, Integral x)
    (hb : ∀ x ∈ xs, sqLen x ≤ (2 : ℚ)^b) {k : ℕ} (hk : k ≤ budget xs.length b) :
    ∀ y ∈ run k xs, ∀ i, ∃ z : ℤ, y i = (z : ℚ) ∧ |z| ≤ 2^loopBits xs.length b := by
  intro y hy i
  obtain ⟨z,hz⟩ := run_integral hi k y hy i
  refine ⟨z,hz,?_⟩
  have h : y i * y i ≤ sqLen y :=
    Finset.single_le_sum (s := Finset.univ) (f := fun j => y j * y j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [hz] at h
  have hsq : z * z ≤ (2 : ℤ)^loopBits xs.length b := by
    exact_mod_cast h.trans (run_budget_bound hb hk y hy)
  exact (show |z| ≤ z * z by
    rw [← abs_mul_abs_self z]
    by_cases he : z = 0
    · simp [he]
    exact le_mul_of_one_le_right (abs_nonneg _) (Int.add_one_le_of_lt (abs_pos.mpr he))).trans hsq

end PlanarHgas.Lattice
