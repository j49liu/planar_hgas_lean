import PlanarHgas.SlpInverse

/-! Rational elimination with a fixed pivot rule. At column j the
pivot equation is the sum of all equations weighted by column j.
The pivot is a sum of squares, so the rule never tests the entries. -/

namespace PlanarHgas.Slp.Fixed

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℚ}
  {b x : ι → ℚ} {B : Finset ι} {j : ι}

def weighted (A : Matrix ι ι ℚ) (j : ι) (b : ι → ℚ) := ∑ u, A u j * b u

def row (A : Matrix ι ι ℚ) (j k : ι) := weighted A j (fun u => A u k)

/-- A nonzero entry certifies positivity. No particular row needs to
be identified by the circuit. -/
theorem pivot_pos (h : Independent A (insert j B)) : 0 < row A j j := by
  obtain ⟨u, hu⟩ := h.pivot
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (A i j))
    ⟨u, Finset.mem_univ _, mul_self_pos.mpr hu⟩

omit [DecidableEq ι] in
private theorem weighted_eq (hs : SolvesOn A B x b) (j : ι) :
    ∑ k ∈ B, row A j k * x k = weighted A j b := by
  simp only [row, weighted, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun u _ => by rw [← Finset.mul_sum, hs u])

def reduced (A : Matrix ι ι ℚ) (j : ι) : Matrix ι ι ℚ :=
  Matrix.of fun u v => A u v - A u j / row A j j * row A j v

def reducedRhs (A : Matrix ι ι ℚ) (j : ι) (b : ι → ℚ) (u : ι) :=
  b u - A u j / row A j j * weighted A j b

omit [DecidableEq ι] in
private theorem reduced_sum (A : Matrix ι ι ℚ) (j u : ι) (B : Finset ι) (y : ι → ℚ) :
    (∑ k ∈ B, reduced A j u k * y k) =
      (∑ k ∈ B, A u k * y k) - A u j / row A j j * ∑ k ∈ B, row A j k * y k := by
  simp only [reduced, Matrix.of_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

-- Any dependence among the remaining columns extends to a dependence
-- among the original columns by solving the weighted equation.
theorem independent_reduced (h : Independent A (insert j B)) (hj : j ∉ B) :
    Independent (reduced A j) B := by
  intro y hy k hk
  let z := Function.update y j (-(∑ l ∈ B, row A j l * y l) / row A j j)
  have hzy (l : ι) (hl : l ∈ B) : z l = y l :=
    Function.update_of_ne (by rintro rfl; exact hj hl) _ _
  have hz (u : ι) : ∑ l ∈ insert j B, A u l * z l = 0 := by
    rw [Finset.sum_insert hj, show (∑ l ∈ B, A u l * z l) = ∑ l ∈ B, A u l * y l from
      Finset.sum_congr rfl (fun l hl => by rw [hzy l hl]), ← hy u, reduced_sum]
    simp only [z, Function.update_self]
    ring
  exact (hzy k hk).symm.trans (h z hz k (Finset.mem_insert_of_mem hk))

theorem solves_reduced (hs : SolvesOn A (insert j B) x b)
    (hj : j ∉ B) (hp : row A j j ≠ 0) :
    SolvesOn (reduced A j) B x (reducedRhs A j b) := by
  intro u
  rw [reduced_sum, reducedRhs, ← hs u, ← weighted_eq hs j, Finset.sum_insert hj,
    Finset.sum_insert hj]
  field_simp
  ring

theorem recover (hs : SolvesOn A (insert j B) x b) (hj : j ∉ B) (hp : row A j j ≠ 0) :
    x j = (weighted A j b - ∑ k ∈ B, row A j k * x k) / row A j j := by
  rw [← weighted_eq hs j, Finset.sum_insert hj, add_sub_cancel_right, mul_div_cancel_left₀ _ hp]

/-- The list fixes the order of elimination before reading the matrix. -/
def solve : List ι → Matrix ι ι ℚ → (ι → ℚ) → ι → ℚ
  | [], _, _ => 0
  | j :: js, A, b =>
    let y := solve js (reduced A j) (reducedRhs A j b)
    Function.update y j
      ((weighted A j b - ∑ k ∈ js.toFinset, row A j k * y k) / row A j j)

def pivots : List ι → Matrix ι ι ℚ → List ℚ
  | [], _ => []
  | j :: js, A => row A j j :: pivots js (reduced A j)

private theorem solve_correct {js : List ι} (ho : js.Nodup) (h : Independent A js.toFinset)
    (hs : SolvesOn A js.toFinset x b) :
    (∀ c ∈ pivots js A, 0 < c) ∧ ∀ k ∈ js.toFinset, solve js A b k = x k := by
  induction js generalizing A b with
  | nil => simp [pivots]
  | cons j js ih =>
    obtain ⟨hj, ho⟩ := List.nodup_cons.mp ho
    have hj' : j ∉ js.toFinset := fun hh => hj (List.mem_toFinset.mp hh)
    rw [List.toFinset_cons] at h hs ⊢
    have hp := pivot_pos h
    obtain ⟨hc, he⟩ := ih ho (independent_reduced h hj') (solves_reduced hs hj' hp.ne')
    refine ⟨?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨hp, hc⟩
    · intro k hk
      rw [solve]
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · rw [Function.update_self, recover hs hj' hp.ne']
        congr 2
        exact Finset.sum_congr rfl (fun l hl => by rw [he l hl])
      · have hne : k ≠ j := fun hkj => hj' (hkj ▸ hk')
        rw [Function.update_of_ne hne]
        exact he k hk'

/-- For every prescribed ordering, all divisors are positive and the output
for the j-th coordinate vector is the j-th column of the inverse. -/
theorem ordered_inverse (hd : A.det ≠ 0) (j : ι) {js : List ι}
    (ho : js.Nodup) (hall : js.toFinset = Finset.univ) :
    (∀ c ∈ pivots js A, 0 < c) ∧
    ∀ i, solve js A (fun u => if u = j then 1 else 0) i = A⁻¹ i j := by
  have h := independent_of_det hd
  have hs := inverse_column hd j
  rw [← hall] at h hs
  obtain ⟨hc, he⟩ := solve_correct ho h hs
  exact ⟨hc, fun i => he i (by rw [hall]; exact Finset.mem_univ _)⟩

variable {S : Set ℚ} {m : ℕ} {z : ℚ}

omit [DecidableEq ι] in
private theorem weighted_cost (j : ι) (hA : ∀ u v, A u v ∈ S) (hb : ∀ u, b u ∈ S) :
    Can S (Fintype.card ι * 2 + 1) (weighted A j b) :=
  Can.sum (fun u => A u j * b u) (fun u => (Can.mem (hA u j)).mul (Can.mem (hb u)))

-- Add the weighted row and right-hand side once. Both elimination and
-- back substitution use these same registers.
omit [DecidableEq ι] in
private theorem share_weighted (j : ι) (hA : ∀ u v, A u v ∈ S) (hb : ∀ u, b u ∈ S)
    (hc : Can ((S ∪ Set.range (row A j)) ∪ Set.range (fun _ : Unit => weighted A j b)) m z) :
    Can S ((Fintype.card ι + 1) * (Fintype.card ι * 2 + 1) + m) z := by
  have hr (v : ι) : Can S (Fintype.card ι * 2 + 1) (row A j v) :=
    weighted_cost j hA (fun u => hA u v)
  have hg := (weighted_cost j hA hb).mono (Set.subset_union_left (t := Set.range (row A j)))
  apply (Can.share (row A j) hr (Can.share (fun _ : Unit => weighted A j b) (fun _ => hg) hc)).weaken
  rw [Fintype.card_unit, Nat.add_mul, add_assoc]

private theorem recover_cost (hs : SolvesOn A (insert j B) x b)
    (hj : j ∉ B) (hp : row A j j ≠ 0)
    (hrow : ∀ k, row A j k ∈ S) (hw : weighted A j b ∈ S) :
    Can (S ∪ x '' (B : Set ι)) (2 * Fintype.card ι + 3) (x j) := by
  let U := S ∪ x '' (B : Set ι)
  have hm (k) : Can U 0 (row A j k) := Can.mem (Or.inl (hrow k))
  have ht : Can U 0 (weighted A j b) := Can.mem (Or.inl hw)
  have hx (k : B) : Can U 0 (x k) := Can.mem (Or.inr ⟨k, k.property, rfl⟩)
  have hd := Can.sum (fun k : B => row A j k * x k) (fun k => (hm k).mul (hx k))
  rw [Fintype.card_coe, Finset.sum_coe_sort B (fun k => row A j k * x k)] at hd
  rw [recover hs hj hp]
  exact ((ht.sub hd).div (hm j) hp).weaken (by have := B.card_le_univ; omega)

omit [Fintype ι] in
private theorem resume {n : ℕ} (hx : Can (S ∪ x '' (B : Set ι)) n (x j))
    (hc : Can (S ∪ x '' (↑(insert j B) : Set ι)) m z) :
    Can (S ∪ x '' (B : Set ι)) (n + m) z := by
  have h := Can.share (fun _ : Unit => x j) (fun _ => hx) (x := z) (m := m)
  rw [Fintype.card_unit, one_mul] at h
  apply h
  apply hc.mono
  rintro w (hw | ⟨k, hk, rfl⟩)
  · exact Or.inl (Or.inl hw)
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Or.inr ⟨(), rfl⟩
    · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)

-- Each step costs (n+1)(2n+1) gates for weighting, 3n(n+1) for
-- elimination, and at most 2n+3 for back substitution.
private def stepCost (n : ℕ) : ℕ := 5 * n^2 + 8 * n + 4

private theorem solve_cost {js : List ι} (ho : js.Nodup)
    (h : Independent A js.toFinset) (hs : SolvesOn A js.toFinset x b)
    (hA : ∀ u v, A u v ∈ S) (hb : ∀ u, b u ∈ S)
    (hc : Can (S ∪ x '' (js.toFinset : Set ι)) m z) :
    Can S (js.toFinset.card * stepCost (Fintype.card ι) + m) z := by
  induction js generalizing A b S m with
  | nil => simpa using hc
  | cons j js ih =>
    obtain ⟨hj', ho⟩ := List.nodup_cons.mp ho
    have hj : j ∉ js.toFinset := fun hh => hj' (List.mem_toFinset.mp hh)
    rw [List.toFinset_cons] at h hs hc ⊢
    have hp := (pivot_pos h).ne'
    let W := (S ∪ Set.range (row A j)) ∪ Set.range (fun _ : Unit => weighted A j b)
    have hSW : S ⊆ W := fun _ ht => Or.inl (Or.inl ht)
    have hrow (k : ι) : row A j k ∈ W := Or.inl (Or.inr ⟨k, rfl⟩)
    have hw : weighted A j b ∈ W := Or.inr ⟨(), rfl⟩
    let f (uv : ι × ι) := reduced A j uv.1 uv.2
    let g := reducedRhs A j b
    let U := W ∪ Set.range f
    let V := U ∪ Set.range g
    have hWV : W ⊆ V := fun _ ht => Or.inl (Or.inl ht)
    have ratio (u : ι) : Can W 1 (A u j / row A j j) :=
      (Can.mem (hSW (hA u j))).div (Can.mem (hrow j)) hp
    have hf (uv : ι × ι) : Can W 3 (f uv) :=
      (Can.mem (hSW (hA uv.1 uv.2))).sub ((ratio uv.1).mul (Can.mem (hrow uv.2)))
    have hg (u : ι) : Can U 3 (g u) :=
      ((Can.mem (hSW (hb u))).sub ((ratio u).mul (Can.mem hw))).mono Set.subset_union_left
    have hback := resume (recover_cost hs hj hp hrow hw)
      (hc.mono (Set.union_subset_union_left _ hSW))
    have htail := ih (S := V) ho (independent_reduced h hj) (solves_reduced hs hj hp)
      (fun u v => Or.inl (Or.inr ⟨(u,v), rfl⟩)) (fun u => Or.inr ⟨u, rfl⟩)
      (hback.mono (Set.union_subset_union_left _ hWV))
    apply (share_weighted j hA hb (Can.share f hf (Can.share g hg htail))).weaken
    rw [Fintype.card_prod, Finset.card_insert_of_notMem hj]
    unfold stepCost
    exact le_of_eq (by ring)

/-- Initialization and n weighted elimination steps for a column of the inverse. -/
def inverseCost (n : ℕ) : ℕ := 5 * n^3 + 8 * n^2 + 5 * n

/-- A nonsingular rational matrix admits a cubic inverse-entry circuit
using only weighted pivots, in any fixed order of the columns. -/
theorem inv_entry {ι : Type} [Fintype ι] [DecidableEq ι] {S : Set ℚ}
    {M : Matrix ι ι ℚ} (hd : M.det ≠ 0) (hm : ∀ i j, M i j ∈ S) (i j : ι) :
    Can S (inverseCost (Fintype.card ι)) (M⁻¹ i j) := by
  let b (u : ι) : ℚ := if u = j then 1 else 0
  have hb (u : ι) : Can S 1 (b u) := by
    unfold b
    split
    · exact (Can.one S).weaken (by decide)
    · exact Can.zero S
  have h' := independent_of_det hd
  have hs := inverse_column hd j
  rw [← Finset.toList_toFinset (Finset.univ : Finset ι)] at h' hs
  have h := solve_cost (S := S ∪ Set.range b) Finset.univ.nodup_toList h' hs
    (fun u v => Or.inl (hm u v)) (fun u => Or.inr ⟨u, rfl⟩)
    (z := M⁻¹ i j) (m := 0) (Can.mem (Or.inr ⟨i, by simp, rfl⟩))
  apply (Can.share b hb h).weaken
  rw [Finset.toList_toFinset, Finset.card_univ]
  unfold stepCost inverseCost
  exact le_of_eq (by ring)

end PlanarHgas.Slp.Fixed
