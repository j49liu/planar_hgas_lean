import PlanarHgas.HermiteGcd

/-! Arithmetic charges for every evaluation of the original Hermite
operator. Polynomial divisions include the work inside the division loop. -/

namespace PlanarHgas.DenseRat.Binary
open Elimination
open private cleared modColumn from PlanarHgas.DenseHermiteReduction

variable {n : ℕ} {a g r p : List ℚ}

/-- One visit for each of the two derivatives, three products and subtraction. -/
def clearedRun (g r p : List ℚ) : List ℚ × ℕ :=
  let u := deriv p
  let v := deriv g
  let x := mul u g
  let y := mul p v
  let w := sub x y
  (mul w r, visit p p + visit g g + visit u g + visit p v + visit x y + visit w r)

theorem clearedRun_eq (g r p : List ℚ) : (clearedRun g r p).1 = cleared g r p := rfl

def clearWidth (n : ℕ) := growth (growth (growth (growth n)))

private theorem six {a b c d e f k : ℕ} (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k)
    (hd : d ≤ k) (he : e ≤ k) (hf : f ≤ k) : a+b+c+d+e+f ≤ 6*k := by omega

theorem clearedRun_bound (hg : Box n g) (hr : Box n r) (hp : Box n p) :
    Box (clearWidth n) (clearedRun g r p).1 ∧
      (clearedRun g r p).2 ≤ 6 * visitBound (clearWidth n) := by
  have hx := hp.deriv.mul hg.grow
  have hy := hp.grow.mul hg.deriv
  have hw := hx.sub_grow hy
  have hc := hw.mul hr.grow.grow.grow
  have h₁ := visit_le hp.grow.grow.grow.grow hp.grow.grow.grow.grow
  have h₂ := visit_le hg.grow.grow.grow.grow hg.grow.grow.grow.grow
  have h₃ := visit_le hp.deriv.grow.grow.grow hg.grow.grow.grow.grow
  have h₄ := visit_le hp.grow.grow.grow.grow hg.deriv.grow.grow.grow
  have h₅ := visit_le hx.grow.grow hy.grow.grow
  have h₆ := visit_le hw.grow hr.grow.grow.grow.grow
  refine ⟨hc,?_⟩
  exact six h₁ h₂ h₃ h₄ h₅ h₆

def operatorRun (g r p : List ℚ) : List ℚ × ℕ :=
  let c := clearedRun g r p
  let u := division false c.1 (mul g g)
  (u.1,c.2 + visit g g + u.2)

theorem operatorRun_eq (g r p : List ℚ) : (operatorRun g r p).1 = column g r p :=
  division_rem (cleared g r p) (mul g g)

def operatorCost (n : ℕ) := 7 * visitBound (clearWidth n) + divisionBound (clearWidth n)

theorem square_ne (h : poly g ≠ 0) : lc (mul g g) ≠ 0 := by
  rw [lc_ne_zero_iff,poly_mul]
  exact mul_ne_zero h h

theorem operatorRun_cost (hg : Box n g) (hr : Box n r) (hp : Box n p) (h : poly g ≠ 0) :
    (operatorRun g r p).2 ≤ operatorCost n := by
  obtain ⟨hc,ht⟩ := clearedRun_bound hg hr hp
  have hm : Box (clearWidth n) (mul g g) := (hg.mul hg).grow.grow.grow
  have hv : visit g g ≤ visitBound (clearWidth n) :=
    visit_le hg.grow.grow.grow.grow hg.grow.grow.grow.grow
  have hd := (division_bound false hc hm (square_ne h)).2
  unfold operatorCost
  exact Nat.add_le_add ((Nat.add_le_add ht hv).trans_eq (Nat.succ_mul 6 _).symm) hd

def targetRun (a g : List ℚ) : List ℚ × ℕ :=
  let u := division false (mul a g) (mul g g)
  (u.1,visit a g + visit g g + u.2)

theorem targetRun_eq (a g : List ℚ) : (targetRun a g).1 = rhs a g :=
  division_rem (mul a g) (mul g g)

def targetCost (n : ℕ) := 2 * visitBound n + divisionBound (growth n)

theorem targetRun_cost (ha : Box n a) (hg : Box n g) (h : poly g ≠ 0) :
    (targetRun a g).2 ≤ targetCost n :=
  Nat.add_le_add (by rw [two_mul]; exact Nat.add_le_add (visit_le ha hg) (visit_le hg hg))
    (division_bound false (ha.mul hg) (hg.mul hg) (square_ne h)).2

end PlanarHgas.DenseRat.Binary
