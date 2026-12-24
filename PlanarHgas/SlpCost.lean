import PlanarHgas.SlpCompile

/-! Relative gate bounds count the number of new gates needed in any valid
program that already contains the specified input values. -/

namespace PlanarHgas.Slp

def Can (S : Set ℚ) (n : ℕ) (x : ℚ) : Prop :=
  ∀ ⦃a : ℕ⦄ (p : Circuit a), p.Valid → S ⊆ Set.range p.val →
  ∃ b, ∃ q : Circuit b, q.Valid ∧ b ≤ a + n ∧ Set.range p.val ⊆ Set.range q.val ∧
    x ∈ Set.range q.val

namespace Can
variable {S T : Set ℚ} {n m : ℕ} {x y : ℚ}

theorem mem (h : x ∈ S) : Can S 0 x := by
  intro a p hp hS
  exact ⟨a, p, hp, le_rfl, Set.Subset.rfl, hS h⟩

private theorem hasOne {a : ℕ} (p : Circuit a) : 1 ∈ Set.range p.val := by
  induction p with
  | one => exact ⟨0,rfl⟩
  | step p op i j ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k.castSucc, by simp only [Circuit.val, Fin.lastCases_castSucc, hk]⟩

theorem one (S : Set ℚ) : Can S 0 1 := by
  intro a p hp _
  exact ⟨a, p, hp, le_rfl, Set.Subset.rfl, hasOne p⟩

theorem mono (hx : Can S n x) (h : S ⊆ T) : Can T n x :=
  by intro a p hp ht; exact hx p hp (h.trans ht)

theorem weaken (hx : Can S n x) (h : n ≤ m) : Can S m x := by
  intro a p hp hS
  obtain ⟨b,q,hq,hb,hpq,hx⟩ := hx p hp hS
  exact ⟨b,q,hq,by omega,hpq,hx⟩

theorem gate (hx : Can S n x) (hy : Can S m y) (op : RatOp) (hd : op = .div → y ≠ 0) :
    Can S (n + m + 1) (op.apply x y) := by
  intro a p hp hS
  obtain ⟨b,q,hq,hb,hpq,hx⟩ := hx p hp hS
  obtain ⟨c,r,hr,hc,hqr,j,hj⟩ := hy q hq (hS.trans hpq)
  obtain ⟨i,hi⟩ := hqr hx
  refine ⟨c+1,r.step op i j,⟨hr,by rw [hj]; exact hd⟩,by omega,?_,Fin.last _,?_⟩
  · intro t ht
    obtain ⟨k,hk⟩ := hqr (hpq ht)
    exact ⟨k.castSucc, by simp only [Circuit.val, Fin.lastCases_castSucc, hk]⟩
  · simp only [Circuit.val, Fin.lastCases_last, hi, hj]

theorem add (hx : Can S n x) (hy : Can S m y) : Can S (n+m+1) (x+y) :=
  hx.gate hy .add (by simp)

theorem sub (hx : Can S n x) (hy : Can S m y) : Can S (n+m+1) (x-y) :=
  hx.gate hy .sub (by simp)

theorem mul (hx : Can S n x) (hy : Can S m y) : Can S (n+m+1) (x*y) :=
  hx.gate hy .mul (by simp)

theorem div (hx : Can S n x) (hy : Can S m y) (hne : y ≠ 0) : Can S (n+m+1) (x/y) :=
  hx.gate hy .div (fun _ => hne)

theorem zero (S : Set ℚ) : Can S 1 0 := by
  simpa using (one S).sub (one S)

variable {ι : Type} [Fintype ι]

theorem sum (f : ι → ℚ) (h : ∀ i, Can S n (f i)) :
    Can S (Fintype.card ι * (n+1)+1) (∑ i, f i) := by
  classical
  suffices h : ∀ t : Finset ι, Can S (t.card * (n+1)+1) (∑ i ∈ t, f i) from h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp [zero]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i).add ih).weaken (by rw [Nat.add_mul, one_mul]; omega)

theorem share (f : ι → ℚ) (h : ∀ i, Can S n (f i)) (g : Can (S ∪ Set.range f) m x) :
    Can S (Fintype.card ι * n + m) x := by
  classical
  intro a p hp hS
  have build (t : Finset ι) : ∃ b, ∃ q : Circuit b, q.Valid ∧ b ≤ a + t.card*n ∧
      Set.range p.val ⊆ Set.range q.val ∧ ∀ i ∈ t, f i ∈ Set.range q.val := by
    induction t using Finset.induction_on with
    | empty => exact ⟨a,p,hp,by simp,Set.Subset.rfl,by simp⟩
    | @insert i t hi ih =>
      obtain ⟨b,q,hq,hb,hpq,ht⟩ := ih
      obtain ⟨c,r,hr,hc,hqr,hi'⟩ := h i q hq (hS.trans hpq)
      refine ⟨c,r,hr,?_,hpq.trans hqr,?_⟩
      · rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]; omega
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi'
        · exact hqr (ht j hj)
  obtain ⟨b,q,hq,hb,hpq,ht⟩ := build Finset.univ
  rw [Finset.card_univ] at hb
  obtain ⟨c,r,hr,hc,hqr,hx⟩ := g q hq (Set.union_subset (hS.trans hpq)
    (Set.range_subset_iff.mpr fun i => ht i (Finset.mem_univ i)))
  exact ⟨c,r,hr,by omega,hpq.trans hqr,hx⟩

theorem circuit (h : Can ∅ n x) : ∃ m ≤ n+1, ∃ p : Circuit m, p.Valid ∧ p.output = x := by
  obtain ⟨b,q,hq,hb,_,i,hi⟩ := h .one trivial (Set.empty_subset _)
  obtain ⟨j,hj⟩ := hasOne q
  refine ⟨b+1,by omega,q.step .mul i j,⟨hq,by simp⟩,?_⟩
  simp [Circuit.output, Circuit.val, RatOp.apply, hi, hj]

end Can
end PlanarHgas.Slp
