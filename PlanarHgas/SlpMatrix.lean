import PlanarHgas.SlpCost
import Mathlib.Data.Matrix.Basic

/-! Entrywise costs for rational matrices. At each iteration we keep a
single copy of the previous matrix, independent of its number of uses. -/

namespace PlanarHgas.Slp

variable {ι : Type} {S T : Set ℚ} {n m : ℕ} {A B : Matrix ι ι ℚ}

/-- A bound for any one requested entry. -/
def Entries (S : Set ℚ) (n : ℕ) (A : Matrix ι ι ℚ) : Prop :=
  ∀ i j, Can S n (A i j)

namespace Entries

theorem mono (ha : Entries S n A) (h : S ⊆ T) : Entries T n A :=
  fun i j => (ha i j).mono h

theorem weaken (ha : Entries S n A) (h : n ≤ m) : Entries S m A :=
  fun i j => (ha i j).weaken h

theorem add (ha : Entries S n A) (hb : Entries S m B) : Entries S (n+m+1) (A+B) :=
  fun i j => (ha i j).add (hb i j)

theorem smul {a : ℚ} (hc : Can S n a) (ha : Entries S m A) : Entries S (n+m+1) (a • A) :=
  fun i j => hc.mul (ha i j)

theorem one [DecidableEq ι] : Entries S 1 (1 : Matrix ι ι ℚ) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact (Can.one S).weaken (by decide)
  · exact Can.zero S

theorem sum {κ : Type} [Fintype κ] (f : κ → Matrix ι ι ℚ) (h : ∀ i, Entries S n (f i)) :
    Entries S (Fintype.card κ * (n+1)+1) (∑ i, f i) := by
  intro i j
  rw [Matrix.sum_apply]
  exact Can.sum (fun k => f k i j) (fun k => h k i j)

variable [Fintype ι]

theorem mul (ha : Entries S n A) (hb : Entries S m B) :
    Entries S (Fintype.card ι * (n+m+1+1)+1) (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Can.sum _ (fun k => (ha i k).mul (hb k j))

/-- Reuse all entries of A as often as needed in the continuation. -/
theorem share (ha : Entries S n A) {x : ℚ}
    (h : ∀ T : Set ℚ, S ⊆ T → (∀ i j, A i j ∈ T) → Can T m x) :
    Can S (Fintype.card ι * Fintype.card ι * n + m) x := by
  rw [← Fintype.card_prod]
  apply Can.share (fun ij : ι × ι => A ij.1 ij.2) (fun ij => ha ij.1 ij.2)
  exact h _ Set.subset_union_left (fun i j => Or.inr ⟨(i,j),rfl⟩)

/-- A polynomial bound for a recurrence of shared matrices. -/
theorem iterate (M : ℕ → Matrix ι ι ℚ) (h₀ : Entries S n (M 0))
    (hstep : ∀ k (T : Set ℚ), S ⊆ T → (∀ i j, M k i j ∈ T) → Entries T m (M (k+1)))
    (k : ℕ) :
    Entries S (Fintype.card ι * Fintype.card ι * (n + k*m)) (M k) := by
  let r := Fintype.card ι
  suffices go : ∀ l, ∀ {y : ℚ} {w : ℕ},
      (∀ T : Set ℚ, S ⊆ T → (∀ i j, M l i j ∈ T) → Can T w y) →
        Can S (r * r * (n+l*m) + w) y by
    intro i j
    exact go k (w := 0) (fun _ _ h => Can.mem (h i j))
  intro l
  induction l with
  | zero =>
    intro y w h
    simpa [r] using h₀.share h
  | succ l ih =>
    intro y w h
    have hs := ih (y := y) (w := r*r*m+w) (fun T hT hM =>
      (hstep l T hT hM).share (fun U hU => h U (hT.trans hU)))
    exact hs.weaken (le_of_eq (by ring))

theorem pow [DecidableEq ι] (ha : Entries S n A) (k : ℕ) :
    Entries S (Fintype.card ι * Fintype.card ι *
      (1 + k * (Fintype.card ι * (0+n+1+1)+1))) (A^k) := by
  apply iterate (fun l => A^l) (by simp only [pow_zero]; exact one)
  intro l T ht h
  rw [pow_succ]
  exact (show Entries T 0 (A^l) from fun i j => Can.mem (h i j)).mul (ha.mono ht)

end Entries
end PlanarHgas.Slp
