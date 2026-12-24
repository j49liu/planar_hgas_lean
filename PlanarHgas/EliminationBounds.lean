import PlanarHgas.EliminationTrace

/-!
# Bit and operation bounds for rational elimination

A call with n+1 unknowns makes a single recursive call. The two evaluations
of its operator use the stored pivot columns of earlier calls, on the
current monomial and on the partial solution, respectively. Projection
of the target uses the same arithmetic as projection of a column.
-/

namespace PlanarHgas.DenseRat.Elimination

open Polynomial Subdivision

variable {N n m b k : ℕ} {f P Q : List ℚ → List ℚ} {a w y : List ℚ}
  {L : ℝ[X] →ₗ[ℝ] ℝ[X]}

theorem Fits.factor (hw : Fits b w) (hy : Fits k y) : Sized (k+b) (factor w y) :=
  (hy (deg w)).div (by rw [← entry_lc]; exact hw _)

theorem Fits.scale (hw : Fits b w) {c : ℚ} (hc : Sized k c) :
    Fits (k+b) (DenseRat.scale c w) := by
  intro i
  have h : entry (DenseRat.scale c w) i = c * entry w i := by
    apply Rat.cast_injective (α := ℝ)
    rw [entry,entry,Rat.cast_mul,← coeff_poly,← coeff_poly,poly_scale,coeff_C_mul]
  rw [h]
  exact hc.mul (hw i)

theorem Fits.neg (hw : Fits b w) : Fits b (DenseRat.neg w) := by
  intro i
  have h : entry (DenseRat.neg w) i = -entry w i := by
    apply Rat.cast_injective (α := ℝ)
    rw [entry,entry,Rat.cast_neg,← coeff_poly,← coeff_poly,poly_neg,coeff_neg]
  rw [h]
  exact (hw i).neg

theorem Fits.add (hw : Fits b w) (hy : Fits k y) :
    Fits (b+k+1) (DenseRat.add w y) := by
  intro i
  have h : entry (DenseRat.add w y) i = entry w i + entry y i := by
    apply Rat.cast_injective (α := ℝ)
    rw [entry,entry,entry,Rat.cast_add,← coeff_poly,← coeff_poly,← coeff_poly,poly_add,coeff_add]
  rw [h]
  exact (hw i).add (hy i)

/-- Assumptions on a full-column-rank, consistent system. -/
structure System (N b : ℕ) (f : List ℚ → List ℚ) (a : List ℚ) : Prop where
  columns : Columns N b f
  target : Fits b a
  valid : ∃ L : ℝ[X] →ₗ[ℝ] ℝ[X], Represents f L ∧ Independent N L ∧
    ∃ p ∈ degreeLT ℝ N, L p = poly a

def partialSolution (n : ℕ) (f P : List ℚ → List ℚ) (a : List ℚ) :=
  linearSolve n (fun z => P (f z)) (P a)

theorem System.solution (hs : System N b f a) (h : Path N f n P) :
    Fits (solutionBits N b) (partialSolution n f P a) := by
  obtain ⟨L,hf,hk,he⟩ := hs.valid
  exact h.solution (solve_bits hf hk he hs.columns hs.target)

/-- The vectors to which the accumulated projections are applied. -/
inductive Argument (N : ℕ) (f : List ℚ → List ℚ) (a : List ℚ) : List ℚ → Prop
  | target : Argument N f a a
  | column (j : ℕ) (hj : j < N) : Argument N f a (f (basis j))
  | recover {n : ℕ} {P : List ℚ → List ℚ} (h : Path N f n P) :
      Argument N f a (f (partialSolution n f P a))

def argumentBits (N b : ℕ) := b + sumBits N b (solutionBits N b)

theorem System.argument (hs : System N b f a) (hy : Argument N f a y) :
    Fits (argumentBits N b) y := by
  cases hy with
  | target => exact hs.target.mono (Nat.le_add_right _ _)
  | column j hj => exact (hs.columns j hj).mono (Nat.le_add_right _ _)
  | recover h =>
    obtain ⟨L,hf,_⟩ := hs.valid
    exact (action_bits hf hs.columns (by unfold partialSolution; rw [solve_length]; exact h.le)
      (hs.solution h)).mono (Nat.le_add_left _ _)

def workBits (N b : ℕ) := projectedBits N b (argumentBits N b)

theorem System.project (hs : System N b f a) (h : Path N f n P) (hy : Argument N f a y) :
    Fits (workBits N b) (P y) := h.bits hs.columns (hs.argument hy)

def eliminationBits (N b : ℕ) := solutionBits N b + 4 * workBits N b + 3

/-- Every vector and scalar in one call to the projection function,
including all calls made while evaluating any later operator. -/
def CancelBound (B : ℕ) (w y : List ℚ) : Prop :=
  Fits B w ∧ Fits B y ∧ Sized B (lc w) ∧ Sized B (factor w y) ∧
  Fits B (scale (factor w y) w) ∧ Fits B (neg (scale (factor w y) w)) ∧
  Fits B (cancel w y)

theorem System.cancel_bound (hs : System N b f a) (h : Path N f (n+1) P) (hy : Argument N f a y)
    {B : ℕ} (hB : eliminationBits N b ≤ B) :
    CancelBound B (P (f (basis n))) (P y) := by
  have hw := hs.project h (.column n h.le)
  have ht := hs.project h hy
  have hr := hw.factor ht
  have hp := hw.scale hr
  have hc := ht.add hp.neg
  unfold CancelBound
  unfold eliminationBits at hB
  exact ⟨hw.mono (by omega),ht.mono (by omega),
    by rw [← entry_lc]; exact (hw _).mono (by omega),hr.mono (by omega),hp.mono (by omega),
    hp.neg.mono (by omega),hc.mono (by omega)⟩

/-- The remaining work outside projection, at any nonterminal call. -/
def RecoveryBound (B n : ℕ) (f P : List ℚ → List ℚ) (a : List ℚ) : Prop :=
    let w := P (f (basis n))
    let Q := fun y => cancel w (P y)
    let u := partialSolution n f Q a
    let r := factor w (P a) - factor w (P (f u))
    Fits B (basis n) ∧ Fits B u ∧ Fits B (P (f u)) ∧
    Sized B (factor w (P a)) ∧ Sized B (factor w (P (f u))) ∧ Sized B r ∧
    Fits B (scale r (basis n)) ∧ Fits B (add u (scale r (basis n))) ∧
    add u (scale r (basis n)) = partialSolution (n+1) f P a

theorem System.recovery (hs : System N b f a) (h : Path N f (n+1) P)
    {B : ℕ} (hB : eliminationBits N b ≤ B) : RecoveryBound B n f P a := by
  have hw := hs.project h (.column n h.le)
  have hu := hs.solution h.step
  have ht := hs.project h .target
  have he := hs.project h (.recover h.step)
  have hv := hw.factor ht
  have hw' := hw.factor he
  have hr := hv.sub hw'
  have hc := (basis_fits n).scale hr
  have hs' := hu.add hc
  unfold RecoveryBound
  dsimp only
  unfold eliminationBits at hB
  refine ⟨(basis_fits n).mono (by omega),hu.mono (by omega),he.mono (by omega),
    hv.mono (by omega),hw'.mono (by omega),hr.mono (by omega),hc.mono (by omega),
    hs'.mono (by omega),?_⟩
  unfold partialSolution
  rw [solve_succ (n := n)]

end PlanarHgas.DenseRat.Elimination
