import PlanarHgas.QuasiFieldData
import PlanarHgas.BitReductions

/-!
# Binary reductions for weighted homogeneous stability

The header consists of p, q and δ in binary. The two lists use the
same rational blocks as HGAS. Their lengths are determined by the header.
-/
namespace PlanarHgas.BitWords
open Quasi Quasi.Input GasInput Slp Slp.Emit

def quasiBits (h : Data) : Word :=
  pack (natWord h.p :: natWord h.q :: natWord h.δ :: ratBlocks (h.left ++ h.right))

abbrev CheckedQuasi := {h : Data // h.Valid}

def splitQuasi (p q δ : ℕ) (xs : List ℚ) : Option CheckedQuasi :=
  let n := slots p q (p+δ)
  let h : Data := ⟨p,q,δ,xs.take n,xs.drop n⟩
  if hv : h.Valid then some ⟨h,hv⟩ else none

def readQuasi (w : Word) : Option CheckedQuasi := do
  let a :: b :: k :: ys ← unpack w | none
  let p ← readNat a
  let q ← readNat b
  let δ ← readNat k
  let xs ← readRats ys
  splitQuasi p q δ xs

theorem readQuasi_quasiBits {h : Data} (hv : h.Valid) :
    readQuasi (quasiBits h) = some ⟨h,hv⟩ := by
  simp [readQuasi,quasiBits,unpack_pack,readNat_natWord,readRats_ratBlocks,splitQuasi,
    ← hv.2.2.2.1,hv]

def qhgas (w : Word) : Prop :=
  ∃ h, readQuasi w = some h ∧ h.val.gas

theorem qhgas_quasiBits {h : Data} (hv : h.Valid) :
    qhgas (quasiBits h) ↔ h.gas := by simp [qhgas,readQuasi_quasiBits hv]

/-- For even-weight inputs, the preliminary tests alone decide stability. -/
def evenQuasi (w : Word) : Bool :=
  match readQuasi w with
  | none => false
  | some h => decide (Even h.val.p ∨ Even h.val.q) && !h.val.rotates && h.val.goodRays

theorem evenQuasi_spec (w : Word) :
    evenQuasi w = true ↔
      ∃ h, readQuasi w = some h ∧ (Even h.val.p ∨ Even h.val.q) ∧ h.val.gas := by
  cases he : readQuasi w with
  | none => simp [evenQuasi,he]
  | some h =>
    simp only [evenQuasi,he,Option.some.injEq,exists_eq_left',Bool.and_eq_true,
      decide_eq_true_eq,Bool.not_eq_true']
    by_cases hr : h.val.rotates = true
    · simp [hr]
      exact h.val.even_reject h.property hr
    · simp [hr,Data.goodRays_spec h.property hr]

/-- Use the same two constant-answer fields for preliminary tests and decoding errors. -/
def answerField (yes : Bool) : Word := integralToGas (pairBits (fixedPair yes))

theorem answerField_spec (yes : Bool) : hgas (answerField yes) ↔ yes = true := by
  rw [answerField,← integralToGas_spec,intsign_pairBits,(fixed_spec yes).2]

def weightedToGas (h : Data) : Word :=
  if h.rotates then
    if Even h.p ∨ Even h.q then answerField false else fieldBits h.output
  else answerField h.goodRays

theorem weightedToGas_spec {h : Data} (hv : h.Valid) : h.gas ↔ hgas (weightedToGas h) := by
  unfold weightedToGas
  split
  · rename_i hr
    split
    · rename_i he
      simp [answerField_spec,Data.even_reject hv hr he]
    · rename_i he
      obtain ⟨hp,hq⟩ := not_or.mp he
      rw [hgas_fieldBits (show 0 < h.output.1 from (Data.degree_spec hv hr).2)]
      exact Data.output_spec hv hr (Nat.not_even_iff_odd.mp hp) (Nat.not_even_iff_odd.mp hq)
  · rename_i hr
    rw [answerField_spec,Data.goodRays_spec hv hr]

def quasiToGas (w : Word) : Word :=
  match readQuasi w with
  | none => answerField false
  | some h => weightedToGas h.val

theorem quasiToGas_spec (w : Word) : qhgas w ↔ hgas (quasiToGas w) := by
  cases he : readQuasi w with
  | none => simp [qhgas,he,quasiToGas,answerField_spec]
  | some h =>
    simp only [qhgas,he,Option.some.injEq,exists_eq_left',quasiToGas]
    exact weightedToGas_spec h.property

def quasiToIntegral (w : Word) : Word := gasToIntegral (quasiToGas w)
def quasiToProgram (w : Word) : Word := gasToProgram (quasiToGas w)

theorem quasiToIntegral_spec (w : Word) : qhgas w ↔ intsign (quasiToIntegral w) :=
  (quasiToGas_spec w).trans (gasToIntegral_spec _)

theorem quasiToProgram_spec (w : Word) : qhgas w ↔ posSLP (quasiToProgram w) :=
  (quasiToGas_spec w).trans (gasToProgram_spec _)

/-- The homogeneous special case reverses the two lists. -/
def unitType (g : FieldData) : Data :=
  ⟨1,1,g.1-1,(List.ofFn g.2.1).reverse,(List.ofFn g.2.2).reverse⟩

theorem unitType_valid {g : FieldData} (hd : 0 < g.1) : (unitType g).Valid := by
  have hs := (Data.positions (p := 1) (q := 1) (δ := g.1-1) (d := g.1)
    one_pos one_pos (by decide) (by omega)).1.2.2
  simp [Data.Valid,unitType,hs]

theorem coeff_reverse {d : ℕ} (a : Fin (d+1) → ℚ) :
    Data.coeff (d := d) (List.ofFn a).reverse = a := by
  funext i
  simp only [Data.coeff,List.reverse_reverse,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

theorem unitType_spec {g : FieldData} (hd : 0 < g.1) :
    fieldGas g ↔ qhgas (quasiBits (unitType g)) := by
  have hv := unitType_valid hd
  have he : (unitType g).p + (unitType g).q + (unitType g).δ =
      (unitType g).p * (unitType g).q * (g.1+1) := by unfold unitType; dsimp; omega
  let L := Data.reduction hv he
  have ha : value (unitType g).first = dense g.1 (realCoeffs g.2.1) := by
    funext x y
    rw [L.first]
    simp [L,Data.reduction,unitType,coeff_reverse,-List.ofFn_succ]
  have hb : value (unitType g).second = dense g.1 (realCoeffs g.2.2) := by
    funext x y
    rw [L.second]
    simp [L,Data.reduction,unitType,coeff_reverse,-List.ofFn_succ]
  rw [qhgas_quasiBits hv,Data.gas,ha,hb,fieldGas]

def gasToQuasi (w : Word) : Word :=
  match readField w with
  | none => []
  | some g => quasiBits (unitType g)

theorem gasToQuasi_spec (w : Word) : hgas w ↔ qhgas (gasToQuasi w) := by
  cases he : readField w with
  | none =>
    have hn : readQuasi [] = none := by rfl
    simp [hgas,he,gasToQuasi,qhgas,hn]
  | some g =>
    simp only [hgas,he,Option.some.injEq,exists_eq_left',gasToQuasi]
    exact unitType_spec (readField_size he).1

end PlanarHgas.BitWords
