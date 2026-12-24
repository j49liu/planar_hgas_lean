import PlanarHgas.HermiteFinishCost
import PlanarHgas.GasIntegralSize

/-!
# From the rational Hermite pair to two encoded integer lists

The common denominator is the product of *all* denominators. We charge
one product per slot for forming it, and a division and multiplication
per slot for clearing. The word width is the combined actual width plus
one. The output charge includes framing every bit of the result.
-/

namespace PlanarHgas.DenseRat.Binary

open BitWords Elimination
variable {n m : ℕ} {a g r x y : List ℚ}

theorem widths_le (hx : Box n x) : GasInput.widths x ≤ n*(n+1) := by
  have aux (l : List ℚ) (hl : ∀ q ∈ l, Subdivision.Sized n q) :
      GasInput.widths l ≤ l.length * (n+1) := by
    induction l with
    | nil => simp [GasInput.widths]
    | cons z l ih =>
      change GasInput.width z + GasInput.widths l ≤ _
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih (fun q hq => hl q (List.mem_cons_of_mem z hq)))
        (Nat.succ_le_succ (max_le (hl z List.mem_cons_self).1 (hl z List.mem_cons_self).2))
  exact (aux x hx.fit.mem).trans (Nat.mul_le_mul_right _ hx.len)

def clearSlots (n : ℕ) := n*(n+1)+n*(n+1)

theorem widths_pair (hx : Box n x) (hy : Box n y) :
    GasInput.widths (x++y) ≤ clearSlots n := by
  rw [show GasInput.widths (x++y) = GasInput.widths x + GasInput.widths y by
    simp [GasInput.widths]]
  exact Nat.add_le_add (widths_le hx) (widths_le hy)

/-- Every partial denominator product divides the full product. -/
theorem partial_size (x y : List ℚ) :
    (common x).size ≤ GasInput.widths (x++y)+1 := by
  have hd : common x ∣ common (x++y) := by
    rw [show common (x++y) = common x * common y by simp [common]]
    exact dvd_mul_right _ _
  exact (Nat.size_le_size ((Nat.le_of_dvd (common_pos _) hd).trans
    (GasInput.common_le_widths (x++y)))).trans_eq Nat.size_pow

theorem wordCost_mono (h : n ≤ m) : wordCost n ≤ wordCost m := by
  unfold wordCost
  gcongr

def clearCharge (x y : List ℚ) :=
  4*((x++y).length+1) * wordCost (GasInput.widths (x++y)+1)

def clearCost (n : ℕ) := 4*(n+n+1) * wordCost (clearSlots n+1)

theorem clearCharge_bound (hx : Box n x) (hy : Box n y) : clearCharge x y ≤ clearCost n := by
  unfold clearCharge
  rw [List.length_append]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (Nat.add_le_add hx.len hy.len))) (wordCost_mono (Nat.succ_le_succ (widths_pair hx hy)))

def encodedLimit (n : ℕ) := GasInput.integralCost (clearSlots n)

theorem encoded_limit (hx : Box n x) (hy : Box n y) :
    (pairBits (clearPair x y)).length ≤ encodedLimit n := by
  apply GasInput.clearPair_size
  have := widths_pair hx hy
  omega

/-- Complete the residual calculation and restore the normalization
by the leading coefficient of the gcd before clearing. -/
def finishRun (a g r : List ℚ) : (List ℤ × List ℤ) × ℕ :=
  let v := reducedRun a g r
  let x := scale (lc g) v.1
  let y := scale (lc g) r
  (clearPair x y,v.2 + visit g g + visit g v.1 + visit g r + clearCharge x y)

theorem finishRun_eq (a g r : List ℚ) :
    (finishRun a g r).1 = clearPair (scale (lc g) (reducedNum a g r)) (scale (lc g) r) := by
  simp only [finishRun,reducedRun_eq]

def finishWidth (n : ℕ) := n + residualWidth n

def finishCost (n : ℕ) := reducedCost n + visitBound n + visitBound (residualWidth n) +
  visitBound n + clearCost (finishWidth n)

theorem finishRun_bound (ha : Box n a) (hg : Box n g) (hr : Box n r) (hne : poly g ≠ 0)
    (hs : Resources (deg g) m n (column g r) (rhs a g)) (hm : m ≤ n) :
    (finishRun a g r).2 ≤ finishCost n ∧
    (pairBits (finishRun a g r).1).length ≤ encodedLimit (finishWidth n) := by
  obtain ⟨hv,tv⟩ := reducedRun_bound ha hg hr hne hs hm
  have hl : n ≤ residualWidth n := Nat.le_add_right _ _
  have hx := hv.scale hg.lead
  have hy := (hr.mono hl).scale hg.lead
  exact ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add tv (visit_le hg hg))
    (visit_le (hg.mono hl) hv)) (visit_le hg hr)) (clearCharge_bound hx hy),
    encoded_limit hx hy⟩

end PlanarHgas.DenseRat.Binary
