import PlanarHgas.SlpCost
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cubic rational circuit bounds for one entry or the whole inverse.
We eliminate columns, retaining all row indices. A pivot row becomes a
zero row, which allows every intermediate system to use the same index type. -/

namespace PlanarHgas.Slp

variable {ι : Type} [DecidableEq ι] {A : Matrix ι ι ℚ} {b x : ι → ℚ} {B : Finset ι}

-- The active columns are independent. This invariant supplies a nonzero
-- pivot in every nonempty intermediate system.
def Independent (A : Matrix ι ι ℚ) (B : Finset ι) : Prop :=
  ∀ y : ι → ℚ, (∀ i, ∑ k ∈ B, A i k * y k = 0) → ∀ k ∈ B, y k = 0

def SolvesOn (A : Matrix ι ι ℚ) (B : Finset ι) (x b : ι → ℚ) : Prop :=
  ∀ i, ∑ k ∈ B, A i k * x k = b i

theorem Independent.pivot {j : ι} (h : Independent A (insert j B)) :
    ∃ i, A i j ≠ 0 := by
  by_contra! hz
  have h₀ (i : ι) : ∑ k ∈ insert j B, A i k * (if k = j then 1 else 0) = 0 := by
    simp [mul_ite, hz]
  simpa using h _ h₀ j (Finset.mem_insert_self _ _)

private def schur (A : Matrix ι ι ℚ) (i j : ι) : Matrix ι ι ℚ :=
  Matrix.of fun u v => A u v - A u j / A i j * A i v

private def rhs (A : Matrix ι ι ℚ) (i j : ι) (b : ι → ℚ) (u : ι) :=
  b u - A u j / A i j * b i

omit [DecidableEq ι] in
private theorem schur_sum (A : Matrix ι ι ℚ) (i j u : ι) (B : Finset ι) (y : ι → ℚ) :
    (∑ k ∈ B, schur A i j u k * y k) =
      (∑ k ∈ B, A u k * y k) - A u j / A i j * ∑ k ∈ B, A i k * y k := by
  simp only [schur, Matrix.of_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib,
    Finset.mul_sum]

private theorem Independent.schur {i j : ι} (h : Independent A (insert j B))
    (hj : j ∉ B) : Independent (schur A i j) B := by
  intro y hy k hk
  let z := Function.update y j (-(∑ l ∈ B, A i l * y l) / A i j)
  have hzy (l : ι) (hl : l ∈ B) : z l = y l :=
    Function.update_of_ne (by rintro rfl; exact hj hl) _ _
  have hz (u : ι) : ∑ l ∈ insert j B, A u l * z l = 0 := by
    rw [Finset.sum_insert hj, show (∑ l ∈ B, A u l * z l) = ∑ l ∈ B, A u l * y l from
      Finset.sum_congr rfl (fun l hl => by rw [hzy l hl]), ← hy u, schur_sum]
    simp only [z, Function.update_self]
    ring
  exact (hzy k hk).symm.trans (h z hz k (Finset.mem_insert_of_mem hk))

private theorem SolvesOn.schur {i j : ι} (h : SolvesOn A (insert j B) x b)
    (hj : j ∉ B) (hp : A i j ≠ 0) : SolvesOn (schur A i j) B x (rhs A i j b) := by
  intro u
  rw [schur_sum, rhs, ← h u, ← h i, Finset.sum_insert hj, Finset.sum_insert hj]
  field_simp
  ring

private theorem SolvesOn.recover {i j : ι} (h : SolvesOn A (insert j B) x b)
    (hj : j ∉ B) (hp : A i j ≠ 0) :
    x j = (b i - ∑ k ∈ B, A i k * x k) / A i j := by
  rw [← h i, Finset.sum_insert hj, add_sub_cancel_right, mul_div_cancel_left₀ _ hp]

variable [Fintype ι]

theorem independent_of_det (hd : A.det ≠ 0) : Independent A Finset.univ := by
  intro y hy k _
  have h : A.mulVec y = 0 := funext hy
  have h₀ : y = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd)))
      (h.trans (Matrix.mulVec_zero A).symm)
  exact congrFun h₀ k

theorem inverse_column (hd : A.det ≠ 0) (j : ι) :
    SolvesOn A Finset.univ (fun i => A⁻¹ i j) (fun i => if i = j then 1 else 0) := by
  intro i
  change (A * A⁻¹) i j = _
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_apply]

variable {S : Set ℚ} {m : ℕ} {z : ℚ}

-- Back substitution needs one dot product, one subtraction and one division.
private theorem recover_cost {i j : ι} (h : SolvesOn A (insert j B) x b)
    (hj : j ∉ B) (hp : A i j ≠ 0)
    (hA : ∀ u v, A u v ∈ S) (hb : ∀ u, b u ∈ S) :
    Can (S ∪ x '' (B : Set ι)) (2 * Fintype.card ι + 3) (x j) := by
  let U := S ∪ x '' (B : Set ι)
  have hm (u v) : Can U 0 (A u v) := Can.mem (Or.inl (hA u v))
  have ht : Can U 0 (b i) := Can.mem (Or.inl (hb i))
  have hx (k : B) : Can U 0 (x k) := Can.mem (Or.inr ⟨k, k.property, rfl⟩)
  have hd := Can.sum (fun k : B => A i k * x k) (fun k => (hm i k).mul (hx k))
  rw [Fintype.card_coe, Finset.sum_coe_sort B (fun k => A i k * x k)] at hd
  rw [h.recover hj hp]
  exact ((ht.sub hd).div (hm i j) hp).weaken (by have := B.card_le_univ; omega)

variable {ρ : Type} [Fintype ρ] {X D : ρ → ι → ℚ}

-- The rows of X index the requested solutions, one per right-hand side.
private def entries (X : ρ → ι → ℚ) (B : Finset ι) : Set ℚ :=
  {w | ∃ l k, k ∈ B ∧ X l k = w}

-- Supply the recovered entries to the rest of the circuit exactly once.
omit [Fintype ι] in
private theorem resume {j : ι} {n : ℕ}
    (hx : ∀ l, Can (S ∪ X l '' (B : Set ι)) n (X l j))
    (hc : Can (S ∪ entries X (insert j B)) m z) :
    Can (S ∪ entries X B) (Fintype.card ρ * n + m) z := by
  refine Can.share (fun l => X l j) (fun l => (hx l).mono ?_) ?_
  · rintro w (hw | ⟨k, hk, rfl⟩)
    · exact Or.inl hw
    · exact Or.inr ⟨l, k, hk, rfl⟩
  apply hc.mono
  rintro w (hw | ⟨l, k, hk, rfl⟩)
  · exact Or.inl (Or.inl hw)
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Or.inr ⟨l, rfl⟩
    · exact Or.inl (Or.inr ⟨l, k, hk, rfl⟩)

/-- A dense Schur update costs at most three gates per entry of the
matrix and the right-hand sides. Back substitution adds at most 2n + 3
gates for each of the r right-hand sides. -/
private def stepCost (n r : ℕ) : ℕ := 3 * n^2 + 5 * n * r + 3 * r

-- Compute all active solution entries once, then run any continuation
-- that uses them. The continuation accounts for register reuse.
private theorem solve_cost (h : Independent A B) (hs : ∀ l, SolvesOn A B (X l) (D l))
    (hA : ∀ u v, A u v ∈ S) (hb : ∀ l u, D l u ∈ S)
    (hc : Can (S ∪ entries X B) m z) :
    Can S (B.card * stepCost (Fintype.card ι) (Fintype.card ρ) + m) z := by
  induction B using Finset.induction_on generalizing A D S m with
  | empty => simpa [entries] using hc
  | @insert j B hj ih =>
    obtain ⟨i, hp⟩ := h.pivot
    let f (uv : ι × ι) := schur A i j uv.1 uv.2
    let g (lu : ρ × ι) := rhs A i j (D lu.1) lu.2
    let U := S ∪ Set.range f
    let V := U ∪ Set.range g
    have hSV : S ⊆ V := fun _ ht => Or.inl (Or.inl ht)
    have ratio (u : ι) : Can S 1 (A u j / A i j) :=
      (Can.mem (hA u j)).div (Can.mem (hA i j)) hp
    have hf (uv : ι × ι) : Can S 3 (f uv) :=
      (Can.mem (hA uv.1 uv.2)).sub ((ratio uv.1).mul (Can.mem (hA i uv.2)))
    have hg (lu : ρ × ι) : Can U 3 (g lu) :=
      ((Can.mem (hb lu.1 lu.2)).sub
        ((ratio lu.2).mul (Can.mem (hb lu.1 i)))).mono Set.subset_union_left
    have hback := resume (fun l => recover_cost (hs l) hj hp hA (hb l)) hc
    have htail := ih (S := V) (h.schur (i := i) hj) (fun l => (hs l).schur hj hp)
      (fun u v => Or.inl (Or.inr ⟨(u,v), rfl⟩)) (fun l u => Or.inr ⟨(l,u), rfl⟩)
      (hback.mono (Set.union_subset_union_left _ hSV))
    apply (Can.share f hf (Can.share g hg htail)).weaken
    rw [Fintype.card_prod, Fintype.card_prod, Finset.card_insert_of_notMem hj]
    unfold stepCost
    exact le_of_eq (by ring)

private theorem inv_columns {M : Matrix ι ι ℚ} (hd : M.det ≠ 0)
    (hm : ∀ i j, M i j ∈ S) (σ : ρ → ι)
    (hc : Can (S ∪ Set.range (fun ij : ι × ρ => M⁻¹ ij.1 (σ ij.2))) m z) :
    Can S (Fintype.card ρ * Fintype.card ι +
      Fintype.card ι * stepCost (Fintype.card ι) (Fintype.card ρ) + m) z := by
  let b (lu : ρ × ι) : ℚ := if lu.2 = σ lu.1 then 1 else 0
  have hb (u : ρ × ι) : Can S 1 (b u) := by
    unfold b
    split
    · exact (Can.one S).weaken (by decide)
    · exact Can.zero S
  have h := solve_cost (S := S ∪ Set.range b) (independent_of_det hd)
    (fun l => inverse_column hd (σ l)) (fun u v => Or.inl (hm u v))
    (fun l u => Or.inr ⟨(l,u), rfl⟩) (hc.mono (by
      rintro w (hw | ⟨⟨i,l⟩, rfl⟩)
      · exact Or.inl (Or.inl hw)
      · exact Or.inr ⟨l, i, Finset.mem_univ _, rfl⟩))
  apply (Can.share b hb h).weaken
  rw [Finset.card_univ, Fintype.card_prod, mul_one, add_assoc]

/-- A cubic bound including initialization of one column of the identity. -/
def inverseCost (n : ℕ) : ℕ := 3 * n^3 + 5 * n^2 + 4 * n

/-- A rational circuit can produce any specified inverse entry from the
matrix entries. Every division uses a nonzero pivot. -/
theorem inv_entry {ι : Type} [Fintype ι] [DecidableEq ι] {S : Set ℚ}
    {M : Matrix ι ι ℚ} (hd : M.det ≠ 0) (hm : ∀ i j, M i j ∈ S) (i j : ι) :
    Can S (inverseCost (Fintype.card ι)) (M⁻¹ i j) := by
  apply (inv_columns hd hm (fun _ : Unit => j) (m := 0)
    (z := M⁻¹ i j) (Can.mem (Or.inr ⟨(i, ()), rfl⟩))).weaken
  rw [Fintype.card_unit]
  unfold inverseCost stepCost
  exact le_of_eq (by ring)

/-- The whole inverse also takes a cubic number of gates, since all
columns of the identity share the same Schur updates. -/
theorem Can.share_inv {M : Matrix ι ι ℚ} (hd : M.det ≠ 0) (hm : ∀ i j, M i j ∈ S)
    (hc : Can (S ∪ Set.range (fun ij : ι × ι => M⁻¹ ij.1 ij.2)) m z) :
    Can S (8 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 + m) z := by
  apply (inv_columns hd hm id hc).weaken
  unfold stepCost
  exact le_of_eq (by ring)

end PlanarHgas.Slp
