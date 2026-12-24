import PlanarHgas.FPSingularCore
import PlanarHgas.FPComparisonBits
import PlanarHgas.FPCharpoly

/-! The binary encoding of singular-value comparison starts with a rational
threshold and continues with one frame per column of signed integers.
Invalid rationals and ragged columns give a negative answer. -/

namespace PlanarHgas.SingularComparison
open BitModel BitWords DenseRat

def rectangular (a : Columns) : Bool :=
  a.all fun x => a.all fun y => decide (x.length = y.length)

theorem rectangular_columns {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    rectangular (columns M) = true := by
  simp [rectangular,columns,List.all_eq_true,List.mem_ofFn]

theorem of_rectangular {a : Columns} (h : rectangular a = true) :
    ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℤ), a = columns M := by
  let m := (a.headD []).length
  have hs (j : Fin a.length) : (a.get j).length = m := by
    have hh : a.headD [] ∈ a := by
      cases a with
      | nil => exact Fin.elim0 j
      | cons x xs => simp
    simp only [rectangular,List.all_eq_true,decide_eq_true_eq] at h
    exact h _ (List.get_mem _ _) _ hh
  let M : Matrix (Fin m) (Fin a.length) ℤ := fun i j => (a.get j)[i.val]?.getD 0
  refine ⟨m,a.length,M,?_⟩
  trans List.ofFn a.get
  · exact (List.ofFn_get a).symm
  apply congrArg List.ofFn
  funext j
  apply List.ext_getElem
  · rw [List.length_ofFn,hs]
  intro i hi hj
  rw [List.getElem_ofFn]
  change (a.get j)[i] = (a.get j)[i]?.getD 0
  rw [List.getElem?_eq_getElem hi]; rfl

theorem rectangular_fp : FP rectangular := by
  have h : FP (fun t : Columns × List ℤ =>
      t.1.map fun y => decide (t.2.length = y.length)) :=
    FP.id.fst.mapWith (FP.id.fst.snd.length.neq FP.id.snd.length)
  have k : FP (fun t : Columns × List ℤ =>
      t.1.all fun y => decide (t.2.length = y.length)) := by
    apply (FP.id.all.comp h).congr
    simp [Function.comp_def]
  apply (FP.id.all.comp (FP.id.mapWith k)).congr
  simp [rectangular,Function.comp_def]

def encode (b : ℚ) (a : Columns) : Word :=
  ComparisonBits.encode (fun x => pack (intBlocks x)) b a

def read : Word → Option (ℚ × Columns) :=
  ComparisonBits.read (fun w => (unpack w).bind readInts)

theorem read_encode (b : ℚ) (a : Columns) : read (encode b a) = some (b,a) :=
  ComparisonBits.read_encode (by simp [unpack_pack,readInts_intBlocks]) _ _

theorem read_fp : FP read := ComparisonBits.read_fp (unpack_fp.bind FP.readInts)

theorem encode_fp : FP (fun t : ℚ × Columns => encode t.1 t.2) :=
  ComparisonBits.encode_fp (pack_fp.comp FP.intBlocks)

/-- A word belongs if its integer matrix has singular-value sum strictly
below the encoded rational threshold. -/
def below (w : Word) : Prop :=
  ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (b : ℚ),
    read w = some (b,columns M) ∧ (∑ i, sv M i) < b

def convert (w : Word) : Word :=
  match read w with
  | none => algBits 0 []
  | some (b,a) => if rectangular a then output charpolyList b a else algBits 0 []

theorem convert_fp : FP convert := by
  have h := (rectangular_fp.comp (FP.id (A := ℚ × Columns)).snd).cond
    (output_fp charpolyList_fp) (.const (algBits 0 []))
  apply (read_fp.option (.const (algBits 0 [])) (h.comp FP.id.snd)).congr
  intro w
  cases he : read w <;> simp [convert,he]

theorem convert_spec (w : Word) : below w ↔ BitWords.algsum (convert w) := by
  have hno : ¬BitWords.algsum (algBits 0 []) := by
    simp [algsum_algBits,AlgSum.accepts,value_nil]
  have hf : CharpolySpec charpolyList := charpolyList_spec
  constructor
  · rintro ⟨m,n,M,b,he,hs⟩
    simp only [convert,he,rectangular_columns,if_true,output_spec hf]
    exact hs
  · intro h
    unfold convert at h
    cases he : read w with
    | none => rw [he] at h; exact (hno h).elim
    | some t =>
      obtain ⟨b,a⟩ := t
      rw [he] at h
      by_cases hr : rectangular a = true
      · obtain ⟨m,n,M,rfl⟩ := of_rectangular hr
        simp only [hr,if_true,output_spec hf] at h
        exact ⟨m,n,M,b,he,h⟩
      · simp [hr,hno] at h

theorem below_encode {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (b : ℚ) :
    below (encode b (columns M)) ↔ (∑ i, sv M i) < b := by
  have hf : CharpolySpec charpolyList := charpolyList_spec
  rw [convert_spec]
  simp [convert,read_encode,rectangular_columns,output_spec hf]

theorem reduces_algsum : Reduces below BitWords.algsum := ⟨_,convert_fp,convert_spec⟩

theorem reduces_hgas : Reduces below hgas := reduces_algsum.trans algsum_reduces_hgas

end PlanarHgas.SingularComparison
