import PlanarHgas.FPIndex
import PlanarHgas.EmitBits

/-! Rational register programs, stored with binary indices. -/
namespace PlanarHgas.BitModel
open Slp

abbrev RatGate := (Bool × Bool) × ℕ × ℕ

def ratOp : RatOp → Bool × Bool
  | .add => (false,false)
  | .sub => (false,true)
  | .mul => (true,false)
  | .div => (true,true)

def ratListing : {n : ℕ} → Circuit n → List RatGate
  | _, .one => []
  | _, .step p op i j => ratListing p ++ [(ratOp op,i.val,j.val)]

theorem ratListing_length {n : ℕ} (p : Circuit n) : (ratListing p).length = n := by
  induction p <;> simp_all [ratListing]

end PlanarHgas.BitModel
