import PlanarHgas.FPFields
import PlanarHgas.FPDenseEval

/-! Clearing denominators by a product computed in the binary cost model. -/
namespace PlanarHgas.BitModel
open DenseRat Polynomial GasInput

theorem nat_prod_bits (xs : List ℕ) : bits xs.prod ≤ bits xs + 2 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hm : (x * xs.prod).size ≤ x.size + xs.prod.size := by
      rw [Nat.size_le,pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp le_rfl) (Nat.size_le.mp le_rfl)
    rw [bits_nat] at ih
    rw [List.prod_cons,bits_cons,bits_nat,bits_nat]
    omega

theorem nat_prod_fp : FP (fun xs : List ℕ => xs.prod) := by
  have he (l : List ℕ) : l.foldr (· * ·) 1 = l.prod := by
    induction l <;> simp_all
  refine (FP.foldr (f := (· * ·)) (z := 1) (FP.id.fst.nmul FP.id.snd)
    (X+C 2) ?_).congr he
  intro xs
  rw [he,eval_add,eval_X,eval_C]
  exact nat_prod_bits xs

theorem common_fp : FP common := nat_prod_fp.comp FP.id.den.map

theorem clear_fp : FP (fun p : ℕ × Coefs => DenseRat.clear p.1 p.2) :=
  FP.id.snd.mapWith (FP.id.snd.num.imul (FP.id.fst.fst.ndiv FP.id.snd.den).toInt)

theorem clearPair_fp : FP (fun p : Coefs × Coefs => clearPair p.1 p.2) := by
  have hd : FP (fun p : Coefs × Coefs => common (p.1 ++ p.2)) :=
    common_fp.comp (FP.id.fst.append FP.id.snd)
  exact (clear_fp.comp (hd.pair FP.id.fst)).pair (clear_fp.comp (hd.pair FP.id.snd))


def radial (t : FieldLists) := DenseRat.add t.2.1 (0 :: t.2.2)
def angularPoly (t : FieldLists) := DenseRat.sub t.2.2 (0 :: t.2.1)

theorem radial_fp : FP radial :=
  add_fp.comp (FP.id.snd.fst.pair ((FP.const 0).cons FP.id.snd.snd))

theorem angularPoly_fp : FP angularPoly :=
  sub_fp.comp (FP.id.snd.snd.pair ((FP.const 0).cons FP.id.snd.fst))

def rotate (t : FieldLists) :=
  let σ := if 0 < Sturm.value (angularPoly t) 0 then (1:ℚ) else -1
  clearPair (scale (-σ) (radial t)) (mul [1,0,1] (angularPoly t))

theorem rotate_fp : FP rotate := by
  have h : FP (fun t => if 0 < Sturm.value (angularPoly t) 0 then (1:ℚ) else -1) := by
    apply (((FP.const 0).qlt (value_fp.comp (angularPoly_fp.pair (.const 0)))).cond
      (.const 1) (.const (-1))).congr
    simp
  exact clearPair_fp.comp ((scale_fp.comp (h.qneg.pair radial_fp)).pair
    (mul_fp.comp ((FP.const [1,0,1]).pair angularPoly_fp)))

theorem rotate_arrays (g : BitWords.FieldData) :
    rotate (arrays g) = rotatingPair g.2.1 g.2.2 := rfl

theorem fixedPair_fp : FP fixedPair :=
  (FP.id.cond (FP.const (fixedPair true)) (.const (fixedPair false))).congr
    (by intro b; cases b <;> rfl)

end PlanarHgas.BitModel
