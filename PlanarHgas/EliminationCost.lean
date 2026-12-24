import PlanarHgas.EliminationTrace

/-!
# Counting rational arithmetic in the elimination loop

A cancellation charges one division, one multiplication for each pivot
entry, one multiplication by −1 for each scaled entry, and one addition
per overlapping slot. The cost supplied for the original operator may
be zero to count only work performed by the solver itself.
-/

namespace PlanarHgas.DenseRat.Elimination

def cancelOps (w y : List ℚ) := 1 + 2*w.length + min w.length y.length

def advance (w : List ℚ) (v : List ℚ × ℕ) :=
  (cancel w v.1,v.2 + cancelOps w v.1)

/-- The pivot is computed once and reused by the smaller operator.
The two divisions in recovery and their difference cost three operations. -/
def counted : ℕ → (List ℚ → List ℚ × ℕ) → List ℚ → List ℚ × ℕ
  | 0, _, _ => ([],0)
  | n+1, f, a =>
    let e := basis n
    let w := f e
    let u := counted n (fun y => advance w.1 (f y)) (cancel w.1 a)
    let v := f u.1
    (add u.1 (scale (factor w.1 a - factor w.1 v.1) e),
      w.2 + cancelOps w.1 a + u.2 + v.2 + 3 + e.length + min u.1.length e.length)

theorem counted_eq (n : ℕ) (f : List ℚ → List ℚ × ℕ) (a : List ℚ) :
    (counted n f a).1 = linearSolve n (fun y => (f y).1) a := by
  induction n generalizing f a with
  | zero => rfl
  | succ n ih => simp only [counted,solve_succ,ih,advance]

def opBound (n m C : ℕ) := n * (2*(C + n*(1+3*m)) + (1+3*m) + 3 + 2*n)

private theorem cancel_le {m : ℕ} {w : List ℚ} (hw : w.length ≤ m) (a : List ℚ) :
    cancelOps w a ≤ 1+3*m := by unfold cancelOps; omega

private theorem cancel_length {m : ℕ} {w y : List ℚ} (hw : w.length ≤ m) (hy : y.length ≤ m) :
    (cancel w y).length ≤ m := by
  rw [cancel,sub,add_length,neg,scale,List.length_map,scale,List.length_map]
  exact max_le hy hw

theorem counted_bound {n m C : ℕ} {f : List ℚ → List ℚ × ℕ} (a : List ℚ)
    (hf : ∀ y : List ℚ, y.length ≤ n → (f y).1.length ≤ m ∧ (f y).2 ≤ C) :
    (counted n f a).2 ≤ opBound n m C := by
  induction n generalizing C f a with
  | zero => simp [counted,opBound]
  | succ n ih =>
    let w := f (basis n)
    let g := fun y => advance w.1 (f y)
    let u := counted n g (cancel w.1 a)
    have hw : w.1.length ≤ m ∧ w.2 ≤ C := hf _ (basis_length n).le
    have hg (y : List ℚ) (hy : y.length ≤ n) :
        (g y).1.length ≤ m ∧ (g y).2 ≤ C+(1+3*m) := by
      obtain ⟨hy',hy''⟩ := hf y (hy.trans (Nat.le_succ n))
      exact ⟨cancel_length hw.1 hy',Nat.add_le_add hy'' (cancel_le hw.1 _)⟩
    have hu : u.2 ≤ opBound n m (C+(1+3*m)) := ih _ hg
    have hl : u.1.length = n := by unfold u; rw [counted_eq,solve_length]
    have hv := (hf u.1 (by omega)).2
    have hc := cancel_le hw.1 a
    change w.2 + cancelOps w.1 a + u.2 + (f u.1).2 + 3 + (basis n).length +
      min u.1.length (basis n).length ≤ _
    rw [basis_length]
    apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hw.2 hc) hu) hv) _) _) _).trans
    rw [hl,min_eq_left (Nat.le_succ _)]
    unfold opBound
    ring_nf
    omega

end PlanarHgas.DenseRat.Elimination
