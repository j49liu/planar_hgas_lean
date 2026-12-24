import PlanarHgas.EliminationProjection
import PlanarHgas.FactorHeightSystem

/-!
# Heights in the recursive solver

Each recursive call uses a projection of the original columns and target.
Back substitution returns successive prefixes of the unique solution.
This also bounds calls of the original operator on partial solutions.
-/

namespace PlanarHgas.DenseRat.Elimination

open Polynomial Subdivision
open FactorHeight (pack pack_coeff degree_pack coeff_of_pack_zero)

variable {n N b k : ℕ} {f P : List ℚ → List ℚ} {y a : List ℚ}
  {L : ℝ[X] →ₗ[ℝ] ℝ[X]}

theorem add_length (x y : List ℚ) : (add x y).length = max x.length y.length := by
  induction x generalizing y with
  | nil => simp [add]
  | cons z x ih =>
    cases y with
    | nil => simp [add]
    | cons w y => rw [add,List.length_cons,ih,List.length_cons,List.length_cons]; omega

theorem basis_length (n : ℕ) : (basis n).length = n+1 := by simp [basis,shift]

theorem basis_poly (n : ℕ) : poly (basis n) = X^n := by
  simp [basis,poly_shift,poly_cons]

theorem basis_fits (n : ℕ) : Fits 1 (basis n) := by
  apply Fits.of_mem (by decide)
  intro x hx
  simp [basis,shift] at hx
  rcases hx with ⟨_,rfl⟩|rfl
  · exact Sized.zero
  · exact Sized.one

theorem solve_length (n : ℕ) (f : List ℚ → List ℚ) (a : List ℚ) :
    (linearSolve n f a).length = n := by
  induction n generalizing f a with
  | zero => rfl
  | succ n ih =>
    rw [solve_succ]
    dsimp only
    rw [add_length,ih,scale,List.length_map,basis_length,max_eq_right (Nat.le_succ _)]

def Represents (f : List ℚ → List ℚ) (L : ℝ[X] →ₗ[ℝ] ℝ[X]) :=
  ∀ x, poly (f x) = L (poly x)

def Independent (N : ℕ) (L : ℝ[X] →ₗ[ℝ] ℝ[X]) :=
  ∀ p ∈ degreeLT ℝ N, L p = 0 → p = 0

def Columns (N b : ℕ) (f : List ℚ → List ℚ) :=
  ∀ j < N, Fits b (f (basis j))

private theorem coeff_pack_map (hf : Represents f L) (v : Fin N → ℚ) (i : ℕ) :
    (L (pack (fun j => (v j : ℝ)))).coeff i =
      ((∑ j : Fin N, entry (f (basis j.val)) i * v j : ℚ) : ℝ) := by
  unfold pack
  simp only [← smul_eq_C_mul,map_sum,map_smul,finsetSum_coeff,coeff_smul,smul_eq_mul,
    Rat.cast_sum,Rat.cast_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [entry,← coeff_poly,hf,basis_poly,mul_comm]

theorem action (hf : Represents f L) (hy : y.length ≤ N) (i : ℕ) :
    entry (f y) i = ∑ j : Fin N, entry (f (basis j.val)) i * entry y j.val := by
  have hd : (poly y).degree < ↑N := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    simp [coeff_poly,List.getElem?_eq_none (hy.trans hk)]
  apply Rat.cast_injective (α := ℝ)
  rw [← coeff_pack_map hf (fun j : Fin N => entry y j.val)]
  simp only [entry,← coeff_poly,pack_coeff hd,hf y]

theorem action_bits (hf : Represents f L) (hc : Columns N b f) (hy : y.length ≤ N)
    (h : Fits k y) : Fits (sumBits N b k) (f y) := by
  intro i
  rw [action hf hy]
  exact sum_sized _ _ (fun j => hc j.val j.isLt i) (fun j => h j.val)

theorem solve_bits (hf : Represents f L) (hk : Independent N L)
    (hex : ∃ p ∈ degreeLT ℝ N, L p = poly a) (hc : Columns N b f) (ha : Fits b a) :
    Fits (solutionBits N b) (linearSolve N f a) := by
  let y := linearSolve N f a
  let u := fun i (j : Fin N) => entry (f (basis j.val)) i
  let x := fun j : Fin N => entry y j.val
  have hx (i : ℕ) : ∑ j, u i j * x j = entry a i := by
    have hy : y.length = N := solve_length ..
    unfold u x
    rw [← action hf hy.le]
    apply Rat.cast_injective (α := ℝ)
    rw [entry,entry,← coeff_poly,← coeff_poly,hf,(linearSolve_spec N f a L hf hex).2]
  have hker (v : Fin N → ℚ) (hv : ∀ i, ∑ j, u i j * v j = 0) : v = 0 := by
    have hp : pack (fun j => (v j : ℝ)) = 0 := by
      apply hk _ (mem_degreeLT.mpr (degree_pack _))
      ext i
      rw [coeff_pack_map hf,coeff_zero]
      exact_mod_cast hv i
    funext j
    exact Rat.cast_injective (α := ℝ) (by
      rw [Pi.zero_apply,Rat.cast_zero]
      exact coeff_of_pack_zero hp j)
  have hs := system_sized u (entry a) x (fun i j => hc j.val j.isLt i) ha hx hker
  intro i
  by_cases hi : i < N
  · exact hs ⟨i,hi⟩
  · have hu : (linearSolve N f a).length ≤ i := by rw [solve_length]; omega
    simpa [entry,List.getElem?_eq_none hu] using
      Sized.zero.mono (show 1 ≤ solutionBits N b by unfold solutionBits; omega)

/-- The exact sequence of projections used in the recursive calls. -/
inductive Path (N : ℕ) (f : List ℚ → List ℚ) : ℕ → (List ℚ → List ℚ) → Prop
  | start : Path N f N id
  | step {n : ℕ} {P : List ℚ → List ℚ} (h : Path N f (n+1) P) :
      Path N f n (fun y => cancel (P (f (basis n))) (P y))

theorem Path.le (h : Path N f n P) : n ≤ N := by
  induction h with
  | start => exact le_rfl
  | step _ ih => omega

theorem Path.eliminates (h : Path N f n P) (hc : Columns N b f) :
    Eliminates (N-n) b P := by
  induction h with
  | start => rw [Nat.sub_self]; exact Eliminates.start _
  | @step n P h ih =>
    have hn := h.le
    rw [show N-n = N-(n+1)+1 by omega]
    exact ih.step (hc n hn)

theorem Path.bits (h : Path N f n P) (hc : Columns N b f) (hy : Fits k y) :
    Fits (projectedBits N b k) (P y) :=
  ((h.eliminates hc).bits hy).mono (projectedBits_mono (Nat.sub_le _ _) le_rfl le_rfl)

theorem Path.length (h : Path N f n P) (hc : ∀ j < N, (f (basis j)).length ≤ k)
    (hy : y.length ≤ k) : (P y).length ≤ k := by
  induction h generalizing y with
  | start => exact hy
  | @step n P h ih =>
    change (cancel (P (f (basis n))) (P y)).length ≤ k
    rw [cancel,sub,add_length,neg,scale,List.length_map,scale,List.length_map]
    exact max_le (ih hy) (ih (hc n h.le))

private theorem head_entry (n : ℕ) (q : ℚ) (y : List ℚ) (i : ℕ) (hi : i < n) :
    entry (add y (scale q (basis n))) i = entry y i := by
  apply Rat.cast_injective (α := ℝ)
  rw [entry,entry,← coeff_poly,← coeff_poly,poly_add,poly_scale,basis_poly,
    coeff_add,coeff_C_mul,coeff_X_pow,if_neg hi.ne,mul_zero,add_zero]

/-- The solution at a recursive call is the prefix of the top-level solution. -/
theorem Path.prefix (h : Path N f n P) (a : List ℚ) {i : ℕ} (hi : i < n) :
    entry (linearSolve n (fun y => P (f y)) (P a)) i = entry (linearSolve N f a) i := by
  induction h with
  | start => rfl
  | @step n P h ih =>
    rw [← ih (Nat.lt_succ_of_lt hi),solve_succ]
    dsimp only
    exact (head_entry n _ _ _ hi).symm

theorem Path.solution (h : Path N f n P) (hy : Fits k (linearSolve N f a)) :
    Fits k (linearSolve n (fun y => P (f y)) (P a)) := by
  intro i
  by_cases hi : i < n
  · rw [h.prefix a hi]; exact hy i
  · simp only [entry,List.getElem?_eq_none (show
      (linearSolve n (fun y => P (f y)) (P a)).length ≤ i by rw [solve_length]; omega),
      Option.getD_none]
    exact Sized.zero.mono (hy i).pos

end PlanarHgas.DenseRat.Elimination
