import PlanarHgas.FPWeightedInput

/-! Weighted monomial exponents and construction of the angular and radial forms. -/
namespace PlanarHgas.BitModel
open Quasi.Input Polynomial

abbrev Mon := ℚ × ℕ × ℕ

def tuple (t : Quasi.Input.Term) : Mon := (t.c,t.i,t.j)
def sparse (f : Form) := f.map tuple

def positions (x : Header × List ℚ) (i : ℕ) : Mon :=
  let p := x.1.1
  let q := x.1.2.1
  let k := x.1.2.2
  (x.2.reverse[i]?.getD 0,offset p q k + q*(x.2.length-1-i),offset q p k + p*i)

theorem positions_fp : FP (fun t : (Header × List ℚ) × ℕ => positions t.1 t.2) := by
  have h : FP (fun t : (Header × List ℚ) × ℕ => t.1.1) := FP.id.fst.fst
  have hx := h.fst
  have hy := h.snd.fst
  have hu := offset_fp.comp h
  have hv := offset_fp.comp (hy.pair (hx.pair h.snd.snd))
  have hl : FP (fun t : (Header × List ℚ) × ℕ => t.1.2) := FP.id.fst.snd
  exact ((hl.reverse.getElem? FP.id.snd).getD (.const 0)).pair
    ((hu.nadd (hy.nmul ((hl.length.nsub (.const 1)).nsub FP.id.snd))).pair
      (hv.nadd (hx.nmul FP.id.snd)))

theorem fromList_fp : FP (fun x : Header × List ℚ =>
    sparse (fromList x.1.1 x.1.2.1 x.1.2.2 x.2)) := by
  apply (FP.id.snd.length.ofFn positions_fp X
    (fun t => by rw [eval_X]; exact (length_le _).trans (Nat.le_add_left ..))).congr
  intro x
  unfold fromList sparse positions
  cases he : x.2.length with
  | zero => rfl
  | succ d =>
    simp only [terms,List.map_ofFn,Function.comp_def,tuple,he,Nat.add_sub_cancel]


theorem first_fp : FP (fun t => sparse (data t).first) :=
  fromList_fp.comp ((FP.id.fst.fst.pair (FP.id.fst.snd.fst.pair
    (FP.id.fst.fst.nadd FP.id.fst.snd.snd))).pair FP.id.snd.fst)

theorem second_fp : FP (fun t => sparse (data t).second) :=
  fromList_fp.comp ((FP.id.fst.fst.pair (FP.id.fst.snd.fst.pair
    (FP.id.fst.snd.fst.nadd FP.id.fst.snd.snd))).pair FP.id.snd.snd)

variable {A : Type} [Width A] {f : A → Form} {c : A → ℚ} {i j : A → ℕ}

theorem FP.times (hf : FP (fun x => sparse (f x))) (hc : FP c) (hi : FP i) (hj : FP j) :
    FP (fun x => sparse (times (c x) (i x) (j x) (f x))) := by
  have h : FP (fun x : A × Mon =>
      (c x.1*x.2.1,i x.1+x.2.2.1,j x.1+x.2.2.2)) :=
    ((hc.comp FP.id.fst).qmul FP.id.snd.fst).pair
      (((hi.comp FP.id.fst).nadd FP.id.snd.snd.fst).pair
        ((hj.comp FP.id.fst).nadd FP.id.snd.snd.snd))
  apply (hf.mapWith h).congr
  simp [sparse,Quasi.Input.times,tuple,Function.comp_def]


theorem FP.joinForms {g : A → Form} (hf : FP (fun x => sparse (f x)))
    (hg : FP (fun x => sparse (g x))) :
    FP (fun x => sparse (f x ++ g x)) :=
  (hf.append hg).congr (by simp [sparse])

theorem weightP_fp : FP (fun t => (data t).p) := FP.id.fst.fst
theorem weightQ_fp : FP (fun t => (data t).q) := FP.id.fst.snd.fst

theorem angularForm_fp : FP (fun t => sparse (data t).angular) :=
  (second_fp.times weightP_fp.toRat (.const 1) (.const 0)).joinForms
    (first_fp.times weightQ_fp.toRat.qneg (.const 0) (.const 1))

theorem radialForm_fp : FP (fun t => sparse (data t).radial) :=
  (first_fp.times weightQ_fp.toRat (((FP.const 2).nmul weightQ_fp).nsub (.const 1))
      (.const 0)).joinForms
    (second_fp.times weightP_fp.toRat (.const 0)
      (((FP.const 2).nmul weightP_fp).nsub (.const 1)))

end PlanarHgas.BitModel
