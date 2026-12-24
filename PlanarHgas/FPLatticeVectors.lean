import PlanarHgas.FPTraceWeights
import PlanarHgas.LatticeRunHeight
import PlanarHgas.RelationLattice
import PlanarHgas.HermitePolynomial

/-! List encodings of the vectors used in the minimal-polynomial
calculation. A linear combination is computed one coordinate at a time. -/
namespace PlanarHgas.BitModel.Relation
open Lattice Polynomial Subdivision

abbrev MatrixList := List Coefs
abbrev Input := MatrixList × Coefs

variable {m : ℕ}
def encode (v : Vec m) : Coefs := List.ofFn v
def matrix (xs : List (Vec m)) : MatrixList := xs.map encode
def data (xs : List (Vec m)) (v : Vec m) : Input := (matrix xs,encode v)

@[simp] theorem encode_length (v : Vec m) : (encode v).length = m := List.length_ofFn
@[simp] theorem matrix_length (xs : List (Vec m)) : (matrix xs).length = xs.length := List.length_map _

def dotQ (x y : Coefs) := (x.zipWith (· * ·) y).sum
def quotient (x y : Coefs) := dotQ x y / dotQ x x
def projected (x y : Coefs) :=
  let c := quotient x y
  x.zipWith (fun a b => b-c*a) y

theorem dotQ_fp : FP (fun t : Coefs × Coefs => dotQ t.1 t.2) :=
  rationalSum_fp.comp (FP.zipWith (FP.id.fst.qmul FP.id.snd))

theorem quotient_fp : FP (fun t : Coefs × Coefs => quotient t.1 t.2) :=
  dotQ_fp.qdiv (dotQ_fp.comp (FP.id.fst.pair FP.id.fst))

theorem projected_fp : FP (fun t : Coefs × Coefs => projected t.1 t.2) := by
  have h : FP (fun t : Coefs × Coefs =>
      t.1.map (fun x => quotient t.1 t.2 * x)) :=
    FP.id.fst.mapWith ((quotient_fp.comp FP.id.fst).qmul FP.id.snd)
  apply ((FP.zipWith (f := fun a b : ℚ => b-a)
    (FP.id.snd.qsub FP.id.fst)).comp (h.pair FP.id.snd)).congr
  intro t
  rw [List.zipWith_map_left]
  rfl

theorem dotQ_eq (x y : Vec m) : dotQ (encode x) (encode y) = dot x y := by
  rw [dotQ,encode,encode,zip_ofFn,List.sum_ofFn]
  rfl

theorem quotient_eq (x y : Vec m) : quotient (encode x) (encode y) = mu x y := by
  rw [quotient,dotQ_eq,dotQ_eq]
  rfl

theorem projected_eq (x y : Vec m) : projected (encode x) (encode y) = encode (proj x y) := by
  simp only [projected,quotient_eq]
  simp only [encode,zip_ofFn]
  rfl

def atPos (xs : Coefs) (i : ℕ) : ℚ := xs[i]?.getD 0

def weighted (ks : List ℤ) (xs : MatrixList) (i : ℕ) :=
  dotQ (asRat ks) (xs.map (fun x => atPos x i))

def difference (v : Coefs) (ks : List ℤ) (xs : MatrixList) :=
  List.ofFn (fun i : Fin v.length => atPos v i.val - weighted ks xs i.val)

theorem weighted_fp : FP (fun t : List ℤ × MatrixList × ℕ => weighted t.1 t.2.1 t.2.2) :=
  dotQ_fp.comp ((asRat_fp.comp FP.id.fst).pair
    (FP.id.snd.fst.mapWith ((FP.id.snd.getElem? FP.id.fst.snd.snd).getD (.const 0))))

theorem difference_fp : FP (fun t : Coefs × List ℤ × MatrixList => difference t.1 t.2.1 t.2.2) := by
  let T := Coefs × List ℤ × MatrixList
  have h : FP (fun t : T × ℕ => atPos t.1.1 t.2 - weighted t.1.2.1 t.1.2.2 t.2) :=
    ((FP.id.fst.fst.getElem? FP.id.snd).getD (.const 0)).qsub
      (weighted_fp.comp (FP.id.fst.snd.fst.pair (FP.id.fst.snd.snd.pair FP.id.snd)))
  exact FP.id.fst.length.ofFn h X (fun x => by
    rw [eval_X]; exact (length_le _).trans (Nat.le_add_right _ _))

theorem atPos_eq (v : Vec m) (i : Fin m) : atPos (encode v) i.val = v i := by
  simp [atPos,encode,i.isLt]

theorem weighted_eq (ks : List ℤ) (xs : List (Vec m)) (i : Fin m) :
    weighted ks (matrix xs) i.val = combine ks xs i := by
  induction ks generalizing xs with
  | nil => simp [weighted,dotQ,asRat,combine]
  | cons z ks ih =>
    cases xs with
    | nil => simp [weighted,dotQ,matrix,combine]
    | cons x xs =>
      change (z:ℚ) * atPos (encode x) i.val + weighted ks (matrix xs) i.val = _
      rw [ih,atPos_eq,combine]
      simp [zsmul_eq_mul]

theorem difference_eq (v : Vec m) (ks : List ℤ) (xs : List (Vec m)) :
    difference (encode v) ks (matrix xs) = encode (v-combine ks xs) := by
  apply List.ext_getElem
  · simp [difference]
  intro i hi hj
  have h : i < m := by simpa only [encode_length] using hj
  simp only [difference,encode,List.getElem_ofFn]
  change atPos (encode v) i - weighted ks (matrix xs) i = (v-combine ks xs) ⟨i,h⟩
  rw [atPos_eq v ⟨i,h⟩,weighted_eq ks xs ⟨i,h⟩]
  rfl

end PlanarHgas.BitModel.Relation
