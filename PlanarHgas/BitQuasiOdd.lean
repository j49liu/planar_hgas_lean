import PlanarHgas.BitQuasi
import PlanarHgas.BitReverse
import PlanarHgas.BitSsr

/-! Fixed odd weights and reductions to and from ALGSUM. -/
namespace PlanarHgas.BitWords
open Quasi Quasi.Input GasInput

variable {p q : ℕ} {g : FieldData}

def qhgasAt (p q : ℕ) (w : Word) : Prop :=
  ∃ h, readQuasi w = some h ∧ h.val.p = p ∧ h.val.q = q ∧ h.val.gas

def quasiToAlg (w : Word) := gasToAlg (quasiToGas w)

theorem quasiToAlg_spec (w : Word) : qhgas w ↔ algsum (quasiToAlg w) :=
  (quasiToGas_spec w).trans (gasToAlg_spec _)

def typeToAlg (p q : ℕ) (w : Word) :=
  match readQuasi w with
  | none => algBits 0 []
  | some h =>
    if h.val.p = p ∧ h.val.q = q then quasiToAlg w else algBits 0 []

theorem typeToAlg_spec (p q : ℕ) (w : Word) : qhgasAt p q w ↔ algsum (typeToAlg p q w) := by
  have hz : ¬algsum (algBits 0 []) := by
    simp [algsum_algBits,AlgSum.accepts,DenseRat.value_nil]
  cases he : readQuasi w with
  | none => simp [qhgasAt,typeToAlg,he,hz]
  | some h =>
    simp only [qhgasAt,typeToAlg,he,Option.some.injEq,exists_eq_left']
    split
    · rename_i hh
      simp [← quasiToAlg_spec,qhgas,he,hh.1,hh.2]
    · rename_i hh
      simp [hz,← and_assoc,hh]

/-- Divide the first component by q and the second by p, then place
the terms in the slots determined by the weighted exponents. -/
def inflate (p q : ℕ) (g : FieldData) : Data :=
  ⟨p,q,p*q*(g.1+1)-(p+q),
    (List.ofFn (fun i => g.2.1 i / q)).reverse,
    (List.ofFn (fun i => g.2.2 i / p)).reverse⟩

theorem inflate_degree (hp : 0 < p) (hq : 0 < q) (hd : 0 < g.1) :
    p+q+(inflate p q g).δ = p*q*(g.1+1) := by
  apply Nat.add_sub_of_le
  calc
    p+q ≤ p*q+p*q := Nat.add_le_add (Nat.le_mul_of_pos_right p hq) (Nat.le_mul_of_pos_left q hp)
    _ = p*q*2 := (mul_two _).symm
    _ ≤ p*q*(g.1+1) := Nat.mul_le_mul_left _ (by omega)

theorem inflate_valid (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (hd : 0 < g.1) :
    (inflate p q g).Valid := by
  obtain ⟨⟨_,_,hl⟩,⟨_,_,hr⟩⟩ := Data.positions hp hq hc (inflate_degree hp hq hd)
  refine ⟨hp,hq,hc,?_,?_⟩
  · exact Eq.trans (by simp [inflate]) hl.symm
  · exact Eq.trans (by simp [inflate]) hr.symm

private theorem unscale {d k : ℕ} (hk : 0 < k) (a : Fin (d+1) → ℚ) (x y : ℝ) :
    k * dense d (realCoeffs fun i => a i / k) x y = dense d (realCoeffs a) x y := by
  simp only [dense,realCoeffs,Rat.cast_div,Rat.cast_natCast,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (show (k:ℝ) ≠ 0 by positivity)]

/-- This includes fields with angular zeros away from both axes. -/
theorem inflate_spec (hp : Odd p) (hq : Odd q) (hc : p.Coprime q) (hd : 0 < g.1)
    (haxes : ∀ X Y : ℝ, X^2+Y^2 = 1 →
      X*dense g.1 (realCoeffs g.2.2) X Y - Y*dense g.1 (realCoeffs g.2.1) X Y = 0 →
      X ≠ 0 ∧ Y ≠ 0) :
    fieldGas g ↔ qhgasAt p q (quasiBits (inflate p q g)) := by
  have hv := inflate_valid hp.pos hq.pos hc hd
  let L := Data.reduction hv (inflate_degree hp.pos hq.pos hd)
  have h₁ : L.G₁ = dense g.1 (realCoeffs g.2.1) := by
    funext x y
    simp only [L,Reduction.G₁,Data.reduction,inflate,coeff_reverse]
    exact unscale hq.pos _ x y
  have h₂ : L.G₂ = dense g.1 (realCoeffs g.2.2) := by
    funext x y
    simp only [L,Reduction.G₂,Data.reduction,inflate,coeff_reverse]
    exact unscale hp.pos _ x y
  have hn : ∀ X Y : ℝ, X^2+Y^2 = 1 → L.Kcirc X Y = 0 → X ≠ 0 ∧ Y ≠ 0 := by
    simp only [Reduction.Kcirc,h₁,h₂]
    exact haxes
  obtain ⟨hP,hQ⟩ := hv.correct
  have hs := L.odd_gas hp hq hd hP.weight hQ.weight hn
  rw [h₁,h₂] at hs
  simp only [qhgasAt,readQuasi_quasiBits hv,Option.some.injEq,exists_eq_left']
  exact ⟨fun h => ⟨rfl,rfl,hs.mpr h⟩,fun h => hs.mp h.2.2⟩

def gasToType (p q : ℕ) (w : Word) : Word :=
  match readField w with
  | none => []
  | some f => quasiBits (inflate p q f)

theorem gasToType_rotating (hp : Odd p) (hq : Odd q) (hc : p.Coprime q)
    (hd : 0 < g.1) (hr : ∀ θ, angular (dense g.1 (realCoeffs g.2.1))
      (dense g.1 (realCoeffs g.2.2)) θ ≠ 0) :
    hgas (fieldBits g) ↔ qhgasAt p q (gasToType p q (fieldBits g)) := by
  rw [gasToType,readField_fieldBits hd,hgas_fieldBits hd]
  apply inflate_spec hp hq hc hd
  intro x y hs hz
  obtain ⟨θ,rfl,rfl⟩ := unit_coordinates hs
  exact (hr θ hz).elim

def integralToType (p q : ℕ) (w : Word) := gasToType p q (integralToGas w)

theorem integralToType_spec (hp : Odd p) (hq : Odd q) (hc : p.Coprime q) (w : Word) :
    intsign w ↔ qhgasAt p q (integralToType p q w) := by
  have aux (a d : List ℤ) :
      hgas (fieldBits (IntegralField.reduce a d)) ↔
      qhgasAt p q (gasToType p q (fieldBits (IntegralField.reduce a d))) := by
    obtain ⟨hd,hr⟩ := IntegralField.reduce_rotates a d
    exact gasToType_rotating hp hq hc hd.pos hr
  rw [integralToType,integralToGas_spec w,integralToGas]
  split <;> apply aux

def algToType (p q : ℕ) (w : Word) := integralToType p q (algToIntegral w)
def ssrToType (p q : ℕ) (w : Word) := integralToType p q (ssrToIntegral w)

theorem algToType_spec (hp : Odd p) (hq : Odd q) (hc : p.Coprime q) (w : Word) :
    algsum w ↔ qhgasAt p q (algToType p q w) :=
  (algToIntegral_spec w).trans (integralToType_spec hp hq hc _)

theorem ssrToType_spec (hp : Odd p) (hq : Odd q) (hc : p.Coprime q) (w : Word) :
    ssr w ↔ qhgasAt p q (ssrToType p q w) :=
  (ssrToIntegral_spec w).trans (integralToType_spec hp hq hc _)

def algToQuasi (w : Word) := gasToQuasi (algToGas w)

theorem algToQuasi_spec (w : Word) : algsum w ↔ qhgas (algToQuasi w) :=
  (algToGas_spec w).trans (gasToQuasi_spec _)

end PlanarHgas.BitWords
