import PlanarHgas.DirectSsrField
import PlanarHgas.FPSquareRoot
import PlanarHgas.FPAlgFold
import PlanarHgas.FPClear
import PlanarHgas.FPSpin
import PlanarHgas.StackControl

/-! Binary polynomial-time reductions of Propositions 7.1 and 7.2.
These maps retain the exact small degrees of the direct construction. -/
namespace PlanarHgas.DirectSsr

open BitWords BitModel DenseRat Polynomial IntegralField
open private slot from PlanarHgas.IntegralFieldReduction

abbrev Input := ℤ × List SsrTerm

theorem term_fp : FP term := by
  have hk : FP (fun t : SsrTerm => ((t.1*t.2:ℤ):ℚ)) :=
    (FP.id.fst.imul FP.id.snd).incl
  exact (hk.cons ((FP.const 0).cons (hk.cons (.const [])))).pair
    (FP.id.snd.incl.cons (.const [0,1]))

theorem forms_fp : FP (fun t : Input => forms t.1 t.2) :=
  combineAll_fp.comp (((FP.id.fst.incl.cons (.const [])).pair (.const [1])).pair
    (term_fp.map.comp FP.id.snd))

theorem integerForms_fp : FP (fun t : Input => integerForms t.1 t.2) :=
  clearPair_fp.comp forms_fp

theorem integral_fp : FP (fun t : Input => integral t.1 t.2) :=
  clearPair_fp.comp ((neg_fp.comp forms_fp.fst).pair
    (mul_fp.comp ((FP.const [1,0,1]).pair forms_fp.snd)))

theorem data_fp : FP (fun t : Input => arrays (data t.1 t.2)) := by
  let n : Input → ℕ := fun t => 2*t.2.length + 1
  have hn : FP n := ((FP.const 2).nmul FP.id.snd.length).nadd (.const 1)
  have hp (t : Input) : n t ≤ (C 2 * X + 1 : ℕ[X]).eval (bits t) := by
    rw [eval_add, eval_mul, eval_C, eval_X, eval_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      ((length_le t.2).trans (Nat.le_add_left ..))) _
  have u := hn.ofFn (slot_fp.comp ((integerForms_fp.comp FP.id.fst).fst.pair FP.id.snd)) _ hp
  have v := hn.ofFn (slot_fp.comp ((integerForms_fp.comp FP.id.fst).snd.pair FP.id.snd)) _ hp
  apply (hn.pair (spinLists_fp.comp (u.pair v))).congr
  intro t
  unfold n
  rw [spinLists_spec]
  rfl

/-- A malformed word or a nonpositive radicand is replaced by the empty zero sum. -/
def parse (w : Word) : Input :=
  match readSsr w with
  | some p => if positiveRadicands p.2 then p else (0,[])
  | none => (0,[])

theorem parse_fp : FP parse := by
  have hc : FP (fun p : Input => if positiveRadicands p.2 then p else (0,[])) :=
    (radicands_fp.comp FP.id.snd).cond FP.id (.const (0,[]))
  apply (readSsr_fp.option (.const (0,[])) (hc.comp FP.id.snd)).congr
  intro w
  unfold parse
  cases readSsr w <;> rfl

theorem parse_spec (w : Word) :
    (∀ t ∈ (parse w).2, 0 < t.2) ∧ (ssr w ↔ ssrValue (parse w).1 (parse w).2 < 0) := by
  have hz : ssrValue 0 [] = 0 := by
    letI : IsEmpty (Fin ([] : List SsrTerm).length) := ⟨fun i => Fin.elim0 i⟩
    unfold ssrValue
    rw [Finset.sum_of_isEmpty]
    simp
  cases he : readSsr w with
  | none => simp [parse,ssr,he,hz]
  | some p =>
    have hs : ssr w ↔ (∀ t ∈ p.2, 0 < t.2) ∧ ssrValue p.1 p.2 < 0 := by
      simp only [ssr,he,Option.some.injEq,exists_eq_left']
    rw [hs,parse,he]
    by_cases h : ∀ t ∈ p.2, 0 < t.2
    · rw [and_iff_right h]
      simp only [if_pos ((positiveRadicands_iff _).mpr h)]
      exact ⟨h,trivial⟩
    · simp only [if_neg ((positiveRadicands_iff _).not.mpr h), h, false_and, hz]
      simp

def toField (w : Word) : Word := fieldBits (data (parse w).1 (parse w).2)
def toIntegral (w : Word) : Word := pairBits (integral (parse w).1 (parse w).2)

theorem toField_fp : FP toField := writeField_fp.comp (data_fp.comp parse_fp)
theorem toIntegral_fp : FP toIntegral := pairBits_fp.comp (integral_fp.comp parse_fp)

theorem toField_spec (w : Word) : ssr w ↔ hgas (toField w) := by
  rw [toField,hgas_fieldBits (by rw [data_degree]; omega),
    (data_spec _ (parse_spec w).1).2.2]
  exact (parse_spec w).2

theorem toIntegral_spec (w : Word) : ssr w ↔ intsign (toIntegral w) := by
  rw [toIntegral,intsign_pairBits,(integral_spec _ (parse_spec w).1).2.2.2]
  exact (parse_spec w).2

theorem output {w : Word} {b : ℤ} {ts : List SsrTerm} (hr : readSsr w = some (b,ts))
    (h : ∀ t ∈ ts, 0 < t.2) :
    readField (toField w) = some (data b ts) ∧ readPair (toIntegral w) = some (integral b ts) := by
  have e : parse w = (b,ts) := by
    simp only [parse,hr,if_pos ((positiveRadicands_iff _).mpr h)]
  rw [toField,toIntegral,e]
  exact ⟨readField_fieldBits (by rw [data_degree]; omega),readPair_pairBits _⟩

theorem machines : Stack.Graph.Polytime toField ∧ Stack.Graph.Polytime toIntegral :=
  ⟨toField_fp.polytime.graph,toIntegral_fp.polytime.graph⟩

-- The first example encodes 2√2 − 3 as a cubic with integer coefficients.
#guard toField (ssrBits (-3) [(2,2)]) ==
  writeField (3,[-2,-2,1,-1],[2,-2,1,1])
#guard toIntegral (ssrBits (-3) [(2,2)]) == pairBits ([2,0,-1],[2,0,3,0,1])
#guard toField (ssrBits (-1) []) == writeField (1,[-1,-1],[1,-1])
#guard toIntegral (ssrBits (-1) [(2,0)]) == toIntegral (ssrBits 0 [])
#guard toField [true] == toField (ssrBits 0 [])

end PlanarHgas.DirectSsr
