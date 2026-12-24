import PlanarHgas.QEQuasi
import PlanarHgas.FOBinary

/-! Fixed weighted types use equal-width signed numerator and
denominator blocks in order of increasing x exponent. Either component
can have no slots. In that case it represents the zero polynomial. -/

namespace PlanarHgas
namespace FixedQuasi
open Quasi.Input BitWords FixedField

def count (p q δ : ℕ) (row : Bool) := slots p q ((if row then q else p) + δ)

def blocks (p q δ : ℕ) := 2 * (count p q δ false + count p q δ true)

def width (p q δ : ℕ) (w : Word) := w.length / blocks p q δ - 1

def slot (p q δ : ℕ) (row : Bool) (i : ℕ) (den : Bool) :=
  2 * ((if row then count p q δ false else 0) + i) + den.toNat

def rowList (p q δ : ℕ) (w : Word) (row : Bool) : List ℚ :=
  List.ofFn fun i : Fin (count p q δ row) =>
    integer w (width p q δ w) (slot p q δ row i.val false) /
      integer w (width p q δ w) (slot p q δ row i.val true)

theorem length_row (p q δ : ℕ) (w : Word) (row : Bool) :
    (rowList p q δ w row).length = count p q δ row := List.length_ofFn

def valid (p q δ : ℕ) (w : Word) : Prop :=
  (0 < p ∧ 0 < q ∧ p.Coprime q) ∧
  (0 < width p q δ w ∧ w.length = (width p q δ w + 1) * blocks p q δ) ∧
  ∀ row (i : Fin (count p q δ row)), integer w (width p q δ w) (slot p q δ row i.val true) ≠ 0

def qhgas (p q δ : ℕ) (w : Word) : Prop :=
  valid p q δ w ∧ (QE.weighted p q δ (rowList p q δ w false) (rowList p q δ w true)).gas

end FixedQuasi

namespace Circuits.FO
open BitWords FixedField Finset QE
open scoped Classical

private theorem magnitude_sum (n : ℕ) (f : ℕ → Bool) :
    magnitude (List.ofFn fun i : Fin n => f i.val) =
      ∑ i ∈ range n, if f i then 2^i else 0 := by
  induction n generalizing f with
  | zero => simp [magnitude]
  | succ n ih =>
    rw [List.ofFn_succ]
    change Nat.bit (f 0) (magnitude (List.ofFn fun i : Fin n => f (i.val+1))) = _
    have he := ih (fun i => f (i+1))
    rw [he,sum_range_succ',Nat.bit_val,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp [pow_succ',mul_ite]
    · cases f 0 <;> simp

private theorem present_digits {m u : Word → ℕ} (hm : Value majority root m)
    (hu : Value majority root u) :
    Presented (fun w => (magnitude (List.ofFn fun i : Fin (m w) =>
      bitAt w (u w + (i.val+1))) : ℝ)) := by
  let p : Powers :=
    { count := m
      limit := m
      exponent := Prod.snd
      active := fun a => bitAt a.1 (u a.1 + (a.2+1)) = true
      num := hm
      top := hm
      exp := .snd
      test := (hu.fst.add (Value.snd.add (.const 1))).read
      bound := fun _ _ h => h.le }
  refine ⟨p,Powers.single (fun _ => False) (.const _ _ False),fun w => ?_⟩
  have ht := magnitude_sum (m w) (fun i => bitAt w (u w + (i+1)))
  dsimp only
  rw [ht]
  simp [Powers.total,Powers.term,p,Powers.single]

private theorem weighted_width (p q δ : ℕ) : Value majority root (FixedQuasi.width p q δ) :=
  (length_value.div (.const (FixedQuasi.blocks p q δ))).sub (.const 1)

private theorem weighted_integer (p q δ j : ℕ) :
    Regular presentedRing (fun w => (integer w (FixedQuasi.width p q δ w) j : ℝ)) := by
  apply Regular.of_mem
  change Presented _
  let start := fun w => (FixedQuasi.width p q δ w + 1)*j
  have hs : Value majority root start := ((weighted_width p q δ).add (.const 1)).mul (.const j)
  have ha := present_digits (weighted_width p q δ) hs
  have hb := Presented.indicator (fun w => bitAt w (start w) = true) hs.read
  have h := ha.mul (Presented.one.add (hb.add hb).neg)
  convert h using 1
  funext w
  simp only [integer,signed,Pi.mul_apply,Pi.add_apply,Pi.neg_apply,Pi.one_apply]
  unfold start
  split <;> simp_all

private theorem weighted_row (p q δ : ℕ) (row : Bool) (i : ℕ) :
    Regular presentedRing
      (fun w => ((FixedQuasi.rowList p q δ w row).reverse[i]?.getD 0 : ℚ)) := by
  by_cases hi : i < FixedQuasi.count p q δ row
  · let j := FixedQuasi.count p q δ row - 1 - i
    apply ((weighted_integer p q δ (FixedQuasi.slot p q δ row j false)).div
      (weighted_integer p q δ (FixedQuasi.slot p q δ row j true))).congr
    intro w
    have he : i < (FixedQuasi.rowList p q δ w row).length := (FixedQuasi.length_row ..).symm ▸ hi
    rw [List.getElem?_reverse he,FixedQuasi.length_row]
    have hj : j < FixedQuasi.count p q δ row := by unfold j; omega
    simp [FixedQuasi.rowList,show FixedQuasi.count p q δ row - 1 - i = j from rfl,hj]
  · apply (Regular.zero presentedRing).congr
    intro w
    rw [List.getElem?_eq_none (by rw [List.length_reverse,FixedQuasi.length_row]; omega)]
    simp

theorem presented_disc {P : Word → Prop} (h : Disc presentedRing P) :
    Bare majority root P := by
  induction h with
  | leaf h =>
    obtain ⟨c,rfl⟩ := h
    exact .const _ _ c
  | branch f _ _ _ hl he hu =>
    have hf : Presented f.val := f.property
    have hneg : Bare majority root (fun w => f.val w < 0) := hf.neg.positive.congr (by simp)
    exact hneg.ite hl (hf.positive.ite hu he)

theorem qhgas_uniform (p q δ : ℕ) : Decides majority (FixedQuasi.qhgas p q δ) := by
  apply decides_iff.mpr
  apply root_tuples_iff.mpr
  by_cases ht : 0 < p ∧ 0 < q ∧ p.Coprime q
  · apply Bare.and
    · apply (Bare.const _ _ _).and
      apply Bare.and
      · have hm := weighted_width p q δ
        exact ((Value.const 0).lt hm).and
          (length_value.eq ((hm.add (.const 1)).mul (.const (FixedQuasi.blocks p q δ))))
      · apply presented_disc
        apply Disc.all
        intro row
        apply Disc.all
        intro i
        exact ((weighted_integer p q δ (FixedQuasi.slot p q δ row i.val true)).eqZero.map Not).congr
          (fun _ => by simp)
    · exact presented_disc (disc_weighted (δ := δ) ht.1 ht.2.1 ht.2.2
        (fun w => FixedQuasi.length_row p q δ w false)
        (fun w => FixedQuasi.length_row p q δ w true)
        (weighted_row p q δ false) (weighted_row p q δ true))
  · exact (Bare.const _ _ False).congr (fun _ => by simp [FixedQuasi.qhgas,FixedQuasi.valid,ht])

end Circuits.FO
end PlanarHgas
