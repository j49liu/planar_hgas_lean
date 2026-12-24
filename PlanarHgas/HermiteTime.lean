import PlanarHgas.HermiteClearCost
import PlanarHgas.DenseHermite

/-!
# Hermite reduction with charged binary operations

The operator is evaluated on demand at every call made by the original
linear solver. The gcd and all divisions run on dense lists. No bound on
the multiplicities of the poles, and no degree gap, are needed here.
-/

namespace PlanarHgas.DenseRat.Binary

open Polynomial Elimination BitWords
variable {n : ℕ} {a d : List ℚ}

/-- The pair component is the result. Erasing the charges recovers
`DenseRat.hermite` on the original integer lists. -/
def rationalRun (a d : List ℚ) : (List ℤ × List ℤ) × ℕ :=
  let g := commonFactor d (deriv d)
  let r := division true d g.1
  let v := finishRun a g.1 r.1
  (v.1,visit d d + g.2 + r.2 + v.2)

def hermiteRun (A D : List ℤ) := rationalRun (asRat A) (asRat D)

theorem hermiteRun_eq (A D : List ℤ) : (hermiteRun A D).1 = hermite A D := by
  simp only [hermiteRun,rationalRun,hermite,finishRun_eq,commonFactor_eq,division_quot]

def splitWidth (n : ℕ) := gcdWidth (growth n)

def systemWidth (n : ℕ) := (n+n) + (splitWidth n +
  (divisionWidth (splitWidth n) + eliminationBits n (systemBits n n)))

def hermiteCost (n : ℕ) := visitBound n + gcdBound (growth n) +
  divisionBound (splitWidth n) + finishCost (systemWidth n)

def hermiteOutput (n : ℕ) := encodedLimit (finishWidth (systemWidth n))

private theorem budget (n g q e : ℕ) :
    let B := (n+n) + (g+(q+e))
    n ≤ B ∧ n+n ≤ B ∧ g ≤ B ∧ q ≤ B ∧ e ≤ B := by dsimp only; omega

private theorem gcd_ne (hne : poly d ≠ 0) : poly (gcd d (deriv d)) ≠ 0 := by
  have he : poly (gcd d (deriv d)) * poly (squarefreePart d) = poly d := by
    rw [poly_gcd,poly_deriv,gcd_mul_squarefreePart]
  exact left_ne_zero_of_mul (he.trans_ne hne)

private theorem resources (ha : Box n a) (hd : Box n d) (hne : poly d ≠ 0)
    {B : ℕ} (hb : eliminationBits n (systemBits n n) ≤ B) :
    let G := gcd d (deriv d)
    Resources (deg G) (n+n) B (column G (squarefreePart d)) (rhs a G) := by
  intro G
  have hg : deg G ≤ n := (factors hd.data hne).1.degree
  have hr (u : List ℚ) : (rem u (mul G G)).length ≤ n+n := by
    apply (rem_length u (square_ne (gcd_ne hne))).trans
    rw [deg_eq,poly_mul]
    apply natDegree_mul_le.trans
    rw [← deg_eq]
    exact Nat.add_le_add hg hg
  exact (primitive_system ha.data hd.data hne).resources (hr _) (fun _ _ => hr _)
    ((eliminationBits_mono hg le_rfl).trans hb)

theorem rationalRun_bound (ha : Box n a) (hd : Box n d) (hne : poly d ≠ 0) :
    (rationalRun a d).2 ≤ hermiteCost n ∧
    (pairBits (rationalRun a d).1).length ≤ hermiteOutput n := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := budget n (splitWidth n) (divisionWidth (splitWidth n))
    (eliminationBits n (systemBits n n))
  have hG : poly (commonFactor d (deriv d)).1 ≠ 0 := by
    rw [commonFactor_eq]
    exact gcd_ne hne
  obtain ⟨hg,tg⟩ := commonFactor_bound hd.grow hd.deriv
  have hd' : Box (splitWidth n) d := hd.grow.mono (Nat.le_add_right _ _)
  obtain ⟨hr,tr⟩ := division_bound true hd' hg ((lc_ne_zero_iff _).mpr hG)
  have hs := resources ha hd hne h₅
  obtain ⟨tv,hv⟩ := finishRun_bound (ha.mono h₁) (hg.mono h₃) (hr.mono h₄) hG
    (m := n+n) (by rw [division_quot,commonFactor_eq]; exact hs) h₂
  exact ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (visit_le hd hd) tg) tr) tv,hv⟩

end PlanarHgas.DenseRat.Binary
