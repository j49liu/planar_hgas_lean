import PlanarHgas.HermiteSolveCost

/-! Cost of the primitive numerator, then one exact quotient to obtain
the residual numerator. This includes the case of zero input numerator. -/

namespace PlanarHgas.DenseRat.Binary
open Elimination
open private cleared from PlanarHgas.DenseHermiteReduction

variable {n m : ℕ} {a g r : List ℚ}

def primitiveRun (a g r : List ℚ) : List ℚ × ℕ :=
  let t := targetRun a g
  let u := solveRun (deg g) (operatorRun g r) t.1
  (u.1,t.2 + u.2 + visit g g)

theorem primitiveRun_eq (a g r : List ℚ) : (primitiveRun a g r).1 = primitiveNum a g r := by
  simp only [primitiveRun,targetRun_eq,solveRun_eq,operatorRun_eq,primitive_eq]

def primitiveCost (n : ℕ) := targetCost n + solveCost n n (operatorCost n) + visitBound n

private theorem solveCost_mono {C B : ℕ} (h : n ≤ m) : solveCost n B C ≤ solveCost m B C := by
  unfold solveCost
  gcongr

theorem primitiveRun_bound (ha : Box n a) (hg : Box n g) (hr : Box n r) (hne : poly g ≠ 0)
    (hs : Resources (deg g) m n (column g r) (rhs a g)) (hm : m ≤ n) :
    Box n (primitiveRun a g r).1 ∧ (primitiveRun a g r).2 ≤ primitiveCost n := by
  have hdeg := hg.data.degree
  have hu := solveRun_cost (C := operatorCost n) hs hm hdeg .start (operatorRun_eq g r)
    (fun _ hz _ => operatorRun_cost hg hr hz hne)
  have hp := hs.solutions .start
  constructor
  · rw [primitiveRun_eq,primitive_eq]
    exact ⟨hp.1.le.trans hdeg,hp.2⟩
  · dsimp only [primitiveRun]
    rw [targetRun_eq]
    exact Nat.add_le_add (Nat.add_le_add (targetRun_cost ha hg hne)
      (hu.trans (solveCost_mono hdeg))) (visit_le hg hg)

def reducedRun (a g r : List ℚ) : List ℚ × ℕ :=
  if lc a = 0 then ([],visit a a)
  else
    let p := primitiveRun a g r
    let c := clearedRun g r p.1
    let x := mul a g
    let q := division true (sub x c.1) (mul g g)
    (q.1,visit a a + p.2 + c.2 + visit a g + visit x c.1 + visit g g + q.2)

theorem reducedRun_eq (a g r : List ℚ) : (reducedRun a g r).1 = reducedNum a g r := by
  simp only [reducedRun,reducedNum]
  split
  · rfl
  simp only [division_quot,clearedRun_eq,primitiveRun_eq]

def residualWidth (n : ℕ) := n + divisionWidth (growth (clearWidth n))

def reducedCost (n : ℕ) := visitBound n + primitiveCost n + 6*visitBound (clearWidth n) +
    visitBound n + visitBound (clearWidth n) + visitBound n + divisionBound (growth (clearWidth n))

private theorem initial_le {a b c d e f j : ℕ} : a ≤ a+b+c+d+e+f+j := by omega

theorem reducedRun_bound (ha : Box n a) (hg : Box n g) (hr : Box n r) (hne : poly g ≠ 0)
    (hs : Resources (deg g) m n (column g r) (rhs a g)) (hm : m ≤ n) :
    Box (residualWidth n) (reducedRun a g r).1 ∧ (reducedRun a g r).2 ≤ reducedCost n := by
  rw [reducedRun]
  split
  · exact ⟨Box.nil (ha.lead.pos.trans_le (Nat.le_add_right _ _)),
      (visit_le ha ha).trans initial_le⟩
  obtain ⟨hp,tp⟩ := primitiveRun_bound ha hg hr hne hs hm
  obtain ⟨hc,tc⟩ := clearedRun_bound hg hr hp
  have hx : Box (clearWidth n) (mul a g) := (ha.mul hg).grow.grow.grow
  have hy : Box (clearWidth n) (mul g g) := (hg.mul hg).grow.grow.grow
  obtain ⟨hq,tq⟩ := division_bound true (hx.sub_grow hc) hy.grow (square_ne hne)
  exact ⟨hq.mono (Nat.le_add_left _ _),
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (visit_le ha ha) tp) tc) (visit_le ha hg)) (visit_le hx hc))
      (visit_le hg hg)) tq⟩

end PlanarHgas.DenseRat.Binary
