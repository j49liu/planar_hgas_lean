import PlanarHgas.RootComparisons
import PlanarHgas.FPComparisonBits
import PlanarHgas.FPForward

/-! Signed integer radicals in ALGSUM. Each summand contains a rational
weight, an integer radicand and a nonempty block of length k. Its first
bit selects the nonpositive or nonnegative real branch. The remaining
bits pad the unary exponent. Both branches of the zero radicand give zero. -/

namespace PlanarHgas.IntegerRoots
open BitModel DenseRat BitWords Polynomial
open private readThen readThen_fp from PlanarHgas.FPAlgebraic

abbrev Term := ℚ × ℤ × Bool × Word

def termBits (t : Term) : Word :=
  pack [intWord t.1.num,intWord t.1.den,intWord t.2.1,t.2.2.1::t.2.2.2]

private def tailPair (ws : List Word) : Option (Bool × Word) :=
  (uncons ws).bind fun t => if t.2.length = 0 then uncons t.1 else none

private def tailData (ws : List Word) : Option (ℤ × Bool × Word) :=
  (uncons ws).bind fun t => (readInt t.1).bind fun z => (tailPair t.2).map fun p => (z,p)

def readTerm (w : Word) : Option Term := (unpack w).bind (readThen tailData)

theorem termBits_fp : FP termBits :=
  pack_fp.comp ((FP.intWord.comp FP.id.fst.num).cons
    ((FP.intWord.comp FP.id.fst.den.toInt).cons
      ((FP.intWord.comp FP.id.snd.fst).cons
        ((FP.id.snd.snd.fst.cons FP.id.snd.snd.snd).cons (.const [])))))

theorem readTerm_fp : FP readTerm := by
  have ht : FP tailPair := by
    apply (FP.id.uncons.bind
      ((FP.id.snd.length.neq (.const 0)).cond FP.id.fst.uncons (.const none))).congr
    intro ws
    simp [tailPair]
  have hd : FP tailData := FP.id.uncons.bind
    ((FP.readInt.comp FP.id.fst).zipOption (ht.comp FP.id.snd))
  exact unpack_fp.bind (readThen_fp hd)

theorem readTerm_termBits (t : Term) : readTerm (termBits t) = some t := by
  simp [readTerm,termBits,unpack_pack,readThen,tailData,tailPair,uncons,readRat_words,
    readInt_intWord]

def encode := ComparisonBits.encode termBits
def read := ComparisonBits.read readTerm

theorem encode_fp : FP (fun t : ℚ × List Term => encode t.1 t.2) :=
  ComparisonBits.encode_fp termBits_fp
theorem read_fp : FP read := ComparisonBits.read_fp readTerm_fp

theorem read_encode (b : ℚ) (ts : List Term) : read (encode b ts) = some (b,ts) :=
  ComparisonBits.read_encode readTerm_termBits _ _

def rad (t : Term) (x : ℝ) : Prop :=
  x^(t.2.2.2.length+1) = (t.2.1:ℝ) ∧ (if t.2.2.1 then x ≤ 0 else 0 ≤ x)

def value (b : ℚ) : List Term → ℝ → Prop
  | [],x => x = (b:ℝ)
  | t::ts,x => ∃ y z : ℝ, rad t y ∧ value b ts z ∧ x = (t.1:ℝ)*y + z

def negative (w : Word) : Prop :=
  ∃ p, read w = some p ∧ ∃ x < 0, value p.1 p.2 x

def summand (t : Term) : Summand :=
  let a := t.2.1
  let u := (|a|:ℤ) + 1
  (t.1, -a :: ((t.2.2.2.map fun _ => (0:ℤ)) ++ [1]),
    if a = 0 then -1 else if t.2.2.1 then -(u:ℚ) else 0,
    if a = 0 then 1 else if t.2.2.1 then 0 else (u:ℚ))

theorem summand_fp : FP summand := by
  have ha := (FP.id (A := Term)).snd.fst
  have hp := ha.ineg.cons (((FP.const (0:ℤ)).map.comp FP.id.snd.snd.snd).append (.const [1]))
  have hu : FP (fun t : Term => ((|t.2.1| + 1 : ℤ):ℚ)) := by
    apply (ha.natAbs.toInt.iadd (.const 1)).incl.congr
    simp
  have hn := (FP.id (A := Term)).snd.snd.fst
  have hz := ha.ieq (.const 0)
  apply (FP.id.fst.pair (hp.pair
    ((hz.cond (.const (-1)) (hn.cond hu.qneg (.const 0))).pair
     (hz.cond (.const 1) (hn.cond (.const 0) hu))))).congr
  simp [summand]

private theorem mono_list (w : Word) :
    intPoly ((w.map fun _ => (0:ℤ)) ++ [1]) = X^w.length := by
  induction w with
  | nil => simp [intPoly]
  | cons b w ih =>
    rw [List.map_cons,List.cons_append,intPoly,ih,List.length_cons]
    simp [pow_succ']

theorem summand_label (t : Term) :
    labelOf (summand t) = kthRootLabel (t.2.2.2.length+1) t.2.1 t.2.2.1 := by
  simp only [labelOf,summand,intPoly,mono_list,map_neg,pow_succ',
    sub_eq_add_neg,Int.cast_add,Int.cast_one,kthRootLabel]
  rw [add_comm]

theorem represents_iff (t : Term) (x : ℝ) :
    (labelOf (summand t)).represents x ↔ rad t x := by
  rw [summand_label]
  rcases t with ⟨c,a,b,w⟩
  simp only [rad]
  constructor
  · intro hx
    have he : x^(w.length+1) = (a:ℝ) := by
      simpa [kthRootLabel,sub_eq_zero] using hx.2.2.2.1
    refine ⟨he,?_⟩
    by_cases h : a = 0
    · rw [h,Int.cast_zero] at he
      simp [eq_zero_of_pow_eq_zero he]
    · have hm := hx.1
      cases b <;> simp [kthRootLabel,h] at hm ⊢
      · exact hm.1.le
      · exact hm.2.le
  · rintro ⟨he,hs⟩
    by_cases h : a = 0
    · subst a
      have h' := kthRootLabel_represents (Nat.succ_pos _) he
        (negative := decide (x<0)) (by simp)
      simpa [kthRootLabel] using h'
    have hx0 : x ≠ 0 := (pow_ne_zero_iff (Nat.succ_ne_zero _)).mp
      (he.trans_ne (Int.cast_ne_zero.mpr h))
    apply kthRootLabel_represents (Nat.succ_pos _) he
    cases b <;> simp at hs ⊢
    · exact hs
    · exact lt_of_le_of_ne hs hx0

theorem value_iff (b : ℚ) (ts : List Term) (x : ℝ) :
    (algInput b (ts.map summand)).hasValue x ↔ value b ts x := by
  induction ts generalizing x with
  | nil => exact value_nil b x
  | cons t ts ih =>
    rw [List.map_cons,value_cons,value]
    simp_rw [represents_iff,ih]
    rfl

def convert (w : Word) : Word :=
  match read w with
  | none => algBits 0 []
  | some (b,ts) => algBits b (ts.map summand)

theorem convert_fp : FP convert := by
  have h := algBits_fp.comp ((FP.id (A := ℚ × List Term)).fst.pair
    (summand_fp.map.comp FP.id.snd))
  apply (read_fp.option (.const (algBits 0 [])) (h.comp FP.id.snd)).congr
  intro w
  unfold convert
  cases read w <;> rfl

theorem convert_spec (w : Word) : negative w ↔ algsum (convert w) := by
  unfold negative convert
  cases read w with
  | none => simp [algsum_algBits,AlgSum.accepts,value_nil]
  | some p =>
    obtain ⟨b,ts⟩ := p
    simp [algsum_algBits,AlgSum.accepts,value_iff]

theorem reduces_algsum : Reduces negative algsum := ⟨_,convert_fp,convert_spec⟩
theorem reduces_hgas : Reduces negative hgas := reduces_algsum.trans algsum_reduces_hgas

end PlanarHgas.IntegerRoots
