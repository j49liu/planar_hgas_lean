import PlanarHgas.LatticeProj
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor

/-!
# Nearest-plane size reduction

Compute the integer coefficients in reverse order. At each step the
coefficients from the projected tail are applied to the original vectors
before rounding the component along the first vector. This retains the
integer span and leaves a rounding error of at most one half in each
orthogonal coordinate.
-/

namespace PlanarHgas.Lattice

variable {m : ℕ}

/-- Integer linear combination of the matching entries of two lists. -/
def combine : List ℤ → List (Vec m) → Vec m
  | [], _ => 0
  | _ :: _, [] => 0
  | k :: ks, x :: xs => k • x + combine ks xs

theorem combine_mem (ks : List ℤ) (xs : List (Vec m)) :
    combine ks xs ∈ Submodule.span ℤ {z | z ∈ xs} := by
  induction ks generalizing xs with
  | nil => exact Submodule.zero_mem _
  | cons k ks ih =>
    cases xs with
    | nil => exact Submodule.zero_mem _
    | cons x xs =>
      rw [combine]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_)) ?_
      · exact List.mem_cons_self
      · exact Submodule.span_mono (fun _ h => List.mem_cons_of_mem x h) (ih xs)

theorem proj_combine (x : Vec m) (ks : List ℤ) (xs : List (Vec m)) :
    proj x (combine ks xs) = combine ks (xs.map (proj x)) := by
  induction ks generalizing xs with
  | nil => simp [combine]
  | cons k ks ih =>
    cases xs <;> simp only [List.map_nil, List.map_cons, combine, proj_zero, proj_add, proj_int, ih]

/-- Integer coefficients from nearest-plane rounding. -/
def coeffs : List (Vec m) → Vec m → List ℤ
  | [], _ => []
  | x :: xs, v =>
    let ks := coeffs (xs.map (proj x)) (proj x v)
    round (mu x (v - combine ks xs)) :: ks
termination_by xs _ => xs.length
decreasing_by simp

def shorten (xs : List (Vec m)) (v : Vec m) : Vec m :=
  v - combine (coeffs xs v) xs

theorem shorten_mem (xs : List (Vec m)) (v : Vec m) :
    v - shorten xs v ∈ Submodule.span ℤ {z | z ∈ xs} := by
  rw [shorten, sub_sub_cancel]
  exact combine_mem _ _

@[simp] theorem shorten_nil (v : Vec m) : shorten [] v = v := by
  rw [shorten, coeffs, combine, sub_zero]

theorem shorten_cons (x : Vec m) (xs : List (Vec m)) (v : Vec m) :
    shorten (x :: xs) v =
      let w := v - combine (coeffs (xs.map (proj x)) (proj x v)) xs
      w - round (mu x w) • x := by
  rw [shorten, coeffs]
  dsimp only
  rw [combine, add_comm, sub_add_eq_sub_sub]

theorem proj_shorten (x : Vec m) (xs : List (Vec m)) (v : Vec m) :
    proj x (shorten (x :: xs) v) = shorten (xs.map (proj x)) (proj x v) := by
  rw [shorten_cons]
  simp only [proj_sub, proj_int, proj_self, smul_zero, sub_zero, proj_combine, shorten]

/-- The full size reduction has a bounded component in the first direction,
even if that vector is zero. -/
theorem mu_shorten (x : Vec m) (xs : List (Vec m)) (v : Vec m) :
    |mu x (shorten (x :: xs) v)| ≤ 1 / 2 := by
  rw [shorten_cons]
  dsimp only
  generalize v - combine _ xs = w
  by_cases hx : sqLen x = 0
  · simp [mu, hx]
  rw [← Int.cast_smul_eq_zsmul ℚ, mu, dot_sub, dot_smul, ← sqLen, sub_div,
    mul_div_cancel_right₀ _ hx]
  exact abs_sub_round (mu x w)

theorem shorten_step (x : Vec m) (xs : List (Vec m)) (v : Vec m) :
    sqLen (shorten (x :: xs) v) ≤
      sqLen (shorten (xs.map (proj x)) (proj x v)) + sqLen x / 4 := by
  have hm := sq_le_sq.mpr (show |mu x (shorten (x :: xs) v)| ≤ |(1:ℚ) / 2| by
    rw [abs_of_pos (by norm_num : (0:ℚ) < 1 / 2)]
    exact mu_shorten _ _ _)
  rw [← proj_shorten, proj_sq]
  linarith only [mul_le_mul_of_nonneg_right hm (sqLen_nonneg x)]

theorem shorten_single (x y : Vec m) :
    sqLen (shorten [x] y) ≤ sqLen (proj x y) + sqLen x / 4 := by
  simpa using shorten_step x [] y

/-- Only the component in the span can increase the squared norm above
the orthogonal residual, by at most a quarter of the budget per vector. -/
theorem shorten_bound {xs : List (Vec m)} {B : ℚ}
    (h : ∀ x ∈ xs, sqLen x ≤ B) (v : Vec m) :
    sqLen (shorten xs v) ≤ sqLen (residual xs v) + xs.length * B / 4 := by
  induction xs, v using residual.induct with
  | case1 v => simp
  | case2 x xs v ih =>
    have ht : ∀ y ∈ xs.map (proj x), sqLen y ≤ B := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact (proj_le _ _).trans (h _ (List.mem_cons_of_mem _ hz))
    have hh : sqLen (shorten (xs.map (proj x)) (proj x v)) ≤
        sqLen (residual (xs.map (proj x)) (proj x v)) + xs.length * B / 4 := by
      simpa using ih (by simpa using ht)
    rw [residual_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [shorten_step x xs v, hh, h _ List.mem_cons_self]

/-- A common squared-length bound on all input vectors controls the output. -/
theorem shorten_input_bound {xs : List (Vec m)} {v : Vec m} {B : ℚ}
    (h : ∀ x ∈ v :: xs, sqLen x ≤ B) :
    sqLen (shorten xs v) ≤ B + xs.length * B / 4 := by
  have hr : ∀ ys : List (Vec m), ∀ w : Vec m, sqLen (residual ys w) ≤ sqLen w := by
    intro ys w
    induction ys, w using residual.induct with
    | case1 => simp
    | case2 x ys w ih =>
      rw [residual_cons]
      exact le_trans (by simpa using ih) (proj_le x w)
  exact (shorten_bound (fun _ hx => h _ (List.mem_cons_of_mem v hx)) v).trans
    (add_le_add_left ((hr xs v).trans (h _ List.mem_cons_self)) _)

end PlanarHgas.Lattice
