import PlanarHgas.SingularComparison
import PlanarHgas.FPPositiveRoots

/-! The integer Gram matrix and the characteristic-polynomial input to
positive-root isolation. Matrices are stored by columns. -/

namespace PlanarHgas.SingularComparison
open BitModel DenseRat Polynomial BitWords

abbrev Columns := List (List ℤ)

def columns {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Columns :=
  List.ofFn fun j => List.ofFn fun i => M i j

def inner (x y : List ℤ) := (x.zipWith (· * ·) y).sum

def gram (a : Columns) : Columns :=
  a.map fun x => a.map fun y => inner x y

theorem gram_columns {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    gram (columns M) = List.ofFn fun i => List.ofFn ((M.transpose * M) i) := by
  simp only [gram,columns,List.map_ofFn,Function.comp_def,inner,zip_ofFn,List.sum_ofFn]
  rfl

private theorem integerSum_fp : FP (fun x : List ℤ => x.sum) := by
  apply (rationalSum_fp.comp FP.id.incl.map).num.congr
  intro x
  have he : (x.map fun z : ℤ => (z:ℚ)).sum = (x.sum : ℚ) := by
    induction x with
    | nil => simp
    | cons y x ih => rw [List.map_cons,List.sum_cons,List.sum_cons,ih,Int.cast_add]
  rw [he,Rat.num_intCast]

theorem gram_fp : FP gram := by
  have hi : FP (fun t : List ℤ × List ℤ => inner t.1 t.2) :=
    integerSum_fp.comp (FP.zipWith (f := fun x y : ℤ => x*y) (FP.id.fst.imul FP.id.snd))
  have hr : FP (fun t : Columns × List ℤ => t.1.map fun y => inner t.2 y) :=
    FP.id.fst.mapWith (hi.comp (FP.id.fst.snd.pair FP.id.snd))
  exact FP.id.mapWith hr

def squareArg (a : List ℤ) : List ℤ := a.flatMap fun z => [z,0]

theorem squareArg_spec (a : List ℤ) :
    intPoly (squareArg a) = (intPoly a).comp (X^2) := by
  induction a with
  | nil => simp [squareArg,intPoly]
  | cons z a ih =>
    rw [show squareArg (z::a) = z::0::squareArg a from rfl,intPoly,intPoly,intPoly,ih]
    simp [add_comp,mul_comp]
    ring

theorem squareArg_fp : FP squareArg :=
  (FP.id.cons (.const [0])).flatMap

/-- This interface needs correctness only on square matrices. -/
def CharpolySpec (f : Columns → List ℤ) : Prop :=
  ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ),
    intPoly (f (List.ofFn fun i => List.ofFn (M i))) = M.charpoly

def coefficients (f : Columns → List ℤ) (a : Columns) : List ℤ := squareArg (f (gram a))

theorem coefficients_fp {f : Columns → List ℤ} (hf : FP f) : FP (coefficients f) :=
  squareArg_fp.comp (hf.comp gram_fp)

theorem coefficients_spec {f : Columns → List ℤ} (hf : CharpolySpec f)
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    intPoly (coefficients f (columns M)) = poly M := by
  rw [coefficients,squareArg_spec,gram_columns,hf]
  rfl

def output (f : Columns → List ℤ) (b : ℚ) (a : Columns) : Word :=
  algBits (-b) (PositiveIsolation.labels (coefficients f a))

theorem output_fp {f : Columns → List ℤ} (hf : FP f) :
    FP (fun t : ℚ × Columns => output f t.1 t.2) :=
  algBits_fp.comp (FP.id.fst.qneg.pair
    (PositiveIsolation.labels_fp.comp ((coefficients_fp hf).comp FP.id.snd)))

theorem output_spec {f : Columns → List ℤ} (hf : CharpolySpec f)
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (b : ℚ) :
    BitWords.algsum (output f b (columns M)) ↔ (∑ i, sv M i) < b := by
  let a := coefficients f (columns M)
  have hp : DenseRat.poly (asRat a) = (poly M).map (algebraMap ℤ ℝ) := by
    rw [← cast_intPoly,coefficients_spec hf]
  have hn : DenseRat.poly (asRat a) ≠ 0 := hp.symm ▸ ((monic M).map _).ne_zero
  have hv := PositiveIsolation.labels_spec hn (-b)
  rw [PositiveIsolation.roots,hp,Rat.cast_neg] at hv
  change (algInput (-b) (PositiveIsolation.labels a)).hasValue
    (-(b:ℝ) + ∑ x ∈ positives M, (multiplicity M x:ℝ)*x) at hv
  rw [sum_pos] at hv
  rw [output,algsum_algBits,AlgSum.accepts_iff hv,neg_add_eq_sub,sub_neg]

end PlanarHgas.SingularComparison
