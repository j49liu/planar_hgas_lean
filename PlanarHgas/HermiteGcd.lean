import PlanarHgas.HermiteDivision

/-! Binary costs of the initial differentiation, gcd and exact quotient.
The gcd runs through the unnormalised dense remainder sequence. -/

namespace PlanarHgas.DenseRat.Binary

open Subdivision
open private gcdAux from PlanarHgas.DenseDiv

variable {n m j k : ℕ} {a b x y : List ℚ}

/-- One leading-coefficient inspection per gcd step. -/
private def gcdLoop : ℕ → List ℚ → List ℚ → List ℚ × ℕ
  | 0, _, b => (b,0)
  | k+1, a, b =>
    if lc a = 0 then (b,visit a b)
    else
      let r := division false b a
      let u := gcdLoop k r.1 a
      (u.1,visit a b + r.2 + u.2)

private theorem gcdLoop_eq (k : ℕ) (a b : List ℚ) : (gcdLoop k a b).1 = gcdAux k a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [gcdLoop,gcdAux]
    split
    · rfl
    · simp only [ih,division_rem]

def gcdWidth (n : ℕ) := n + remBits n n

private theorem gcd_box (ha : Box n a) (hb : Box n b) (h : RemChain b a j y x) :
    Box (gcdWidth n) x ∧ Box (gcdWidth n) y := by
  obtain ⟨hy,hx⟩ := h.length_le hb.len ha.len
  obtain ⟨cy,cx⟩ := h.bits hb.len ha.len hb.fit.mem ha.fit.mem
  have hc : 0 < remBits n n := by unfold remBits; dsimp only; omega
  exact ⟨⟨hx.trans (Nat.le_add_right _ _),(Elimination.Fits.of_mem hc cx).mono
      (Nat.le_add_left _ _)⟩,
    ⟨hy.trans (Nat.le_add_right _ _),(Elimination.Fits.of_mem hc cy).mono
      (Nat.le_add_left _ _)⟩⟩

def gcdStep (n : ℕ) := visitBound (gcdWidth n) + divisionBound (gcdWidth n)

private theorem gcdLoop_bound (ha : Box n a) (hb : Box n b) (h : RemChain b a j y x) (k : ℕ) :
    Box (gcdWidth n) (gcdLoop k x y).1 ∧ (gcdLoop k x y).2 ≤ k * gcdStep n := by
  induction k generalizing j x y with
  | zero => exact ⟨(gcd_box ha hb h).2,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨hx,hy⟩ := gcd_box ha hb h
    have hv := visit_le hx hy
    rw [gcdLoop,Nat.succ_mul]
    split
    · exact ⟨hy,hv.trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))⟩
    rename_i hn
    obtain ⟨hz,ht⟩ := ih (h.step hn (Or.inl rfl))
    have hd := (division_bound false hy hx hn).2
    dsimp only
    rw [division_rem]
    exact ⟨hz,(Nat.add_le_add (Nat.add_le_add hv hd) ht).trans_eq (Nat.add_comm _ _)⟩

def commonFactor (a b : List ℚ) :=
  let r := gcdLoop (deg a + 1) a b
  (trim r.1,visit a b + r.2 + visit r.1 r.1)

theorem commonFactor_eq (a b : List ℚ) : (commonFactor a b).1 = gcd a b := by
  simp only [commonFactor,gcdLoop_eq,gcd]

def gcdBound (n : ℕ) := visitBound n + (n+1)*gcdStep n + visitBound (gcdWidth n)

theorem commonFactor_bound (ha : Box n a) (hb : Box n b) :
    Box (gcdWidth n) (commonFactor a b).1 ∧ (commonFactor a b).2 ≤ gcdBound n := by
  obtain ⟨hr,ht⟩ := gcdLoop_bound ha hb RemChain.start (deg a + 1)
  exact ⟨hr.trim,Nat.add_le_add (Nat.add_le_add (visit_le ha hb)
    (ht.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ha.data.degree 1)))) (visit_le hr hr)⟩

end PlanarHgas.DenseRat.Binary
