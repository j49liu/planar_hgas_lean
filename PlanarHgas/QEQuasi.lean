import PlanarHgas.QEFixed
import PlanarHgas.QuasiFieldData

/-! Fixed weighted types. The angular test and the radial sign on all
angular zeros use two real coordinates. In the rotating odd case the
relabelled field has fixed ordinary degree. -/

namespace PlanarHgas.QE
open Quasi Quasi.Input GasInput BitWords

variable {A : Type} {R : Subring (A → ℝ)} {p q δ m n : ℕ}
  {a b : A → List ℚ}

private theorem power_reg {x : A → ℝ} (hx : Regular R x) (k : ℕ) :
    Regular R (fun t => (x t)^k) := by
  induction k with
  | zero => simpa using Regular.one R
  | succ k ih => simpa only [pow_succ] using ih.mul hx

private theorem regular_weighted (p q k : ℕ) (hl : ∀ t, (a t).length = m)
    (ha : ∀ i : ℕ, Regular R (fun t => ((a t).reverse[i]?.getD 0 : ℚ)))
    {x y : A → ℝ} (hx : Regular R x) (hy : Regular R y) :
    Regular R (fun t => value (fromList p q k (a t)) (x t) (y t)) := by
  cases m with
  | zero =>
    apply (Regular.zero R).congr
    intro t
    simp [fromList,hl,value]
  | succ d =>
    let c : A → Fin (d+1) → ℝ := fun t i => ((a t).reverse[i.val]?.getD 0 : ℚ)
    have hd := regular_dense (a := c) (fun i => ha i.val) (power_reg hx q) (power_reg hy p)
    apply (((power_reg hx (offset p q k)).mul (power_reg hy (offset q p k))).mul hd).congr
    exact fun t => (value_fromList rfl rfl (hl t) (x t) (y t)).symm

private theorem universal_plane {P : A → ℝ → ℝ → Prop}
    (h : Disc (extendComplex R) (fun z => P z.1 z.2.re z.2.im)) :
    Disc R (fun t => ∀ x y, P t x y) :=
  (projects.forall_complex h).congr (fun _ => propext
    ⟨fun f x y => f ⟨x,y⟩, fun f z => f z.re z.im⟩)

def weighted (p q δ : ℕ) (a b : List ℚ) : Data := ⟨p,q,δ,a,b⟩

theorem disc_weighted (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hl : ∀ t, (a t).length = slots p q (p+δ))
    (hr : ∀ t, (b t).length = slots p q (q+δ))
    (ha : ∀ i : ℕ, Regular R (fun t => ((a t).reverse[i]?.getD 0 : ℚ)))
    (hb : ∀ i : ℕ, Regular R (fun t => ((b t).reverse[i]?.getD 0 : ℚ))) :
    Disc R (fun t => (weighted p q δ (a t) (b t)).gas) := by
  classical
  let F := fun t => weighted p q δ (a t) (b t)
  have hv (t) : (F t).Valid := ⟨hp,hq,hc,hl t,hr t⟩
  let P := fun t => value (F t).first
  let Q := fun t => value (F t).second
  have hx := Regular.of_mem (extendComplex_re R)
  have hy := Regular.of_mem (extendComplex_im R)
  have hP : Regular (extendComplex R) (fun z => P z.1 z.2.re z.2.im) :=
    regular_weighted (a := fun z : A × ℂ => a z.1) p q (p+δ) (fun z => hl z.1)
      (fun i => (ha i).pullback Prod.fst fun u => extendComplex_fst u.property) hx hy
  have hQ : Regular (extendComplex R) (fun z => Q z.1 z.2.re z.2.im) :=
    regular_weighted (a := fun z : A × ℂ => b z.1) p q (q+δ) (fun z => hr z.1)
      (fun i => (hb i).pullback Prod.fst fun u => extendComplex_fst u.property) hx hy
  have hS : Disc (extendComplex R) (fun z => OnS p q z.2.re z.2.im) :=
    ((((power_reg hx (2*q)).add (power_reg hy (2*p))).sub (.one _)).eqZero).congr
      (fun _ => propext sub_eq_zero)
  have hK : Disc (extendComplex R)
      (fun z => K p q (P z.1) (Q z.1) z.2.re z.2.im = 0) :=
    ((((Regular.natCast _ p).mul hx).mul hQ).sub (((Regular.natCast _ q).mul hy).mul hP)).eqZero
  have hN : Regular (extendComplex R) (fun z => N p q (P z.1) (Q z.1) z.2.re z.2.im) :=
    (((Regular.natCast _ q).mul (power_reg hx _)).mul hP).add
      (((Regular.natCast _ p).mul (power_reg hy _)).mul hQ)
  have hneg := (hN.sign.map (· = -1)).congr (fun _ => propext (negative_iff _).symm)
  have hrot : Disc R (fun t => Rotating p q (P t) (Q t)) :=
    universal_plane (P := fun t x y => OnS p q x y → K p q (P t) (Q t) x y ≠ 0)
      (hS.zip hK (fun s k => s → ¬ k))
  have htest := universal_plane (P := fun t x y =>
      OnS p q x y → K p q (P t) (Q t) x y = 0 → N p q (P t) (Q t) x y < 0)
    (hS.zip (hK.zip hneg (fun k u => k → u)) (fun s e => s → e))
  have hn : Disc R (fun t => ¬ Rotating p q (P t) (Q t) ∧ (F t).gas) := by
    apply ((hrot.map Not).zip htest And).congr
    intro t
    obtain ⟨hu,hv'⟩ := (hv t).correct
    exact propext (and_congr_right fun h =>
      (nonrotating_gas (δ := δ) hp hq hu.weight hv'.weight h).symm)
  let d := (p+q+δ)/(p*q)-1
  have hu : Disc R (fun t => Rotating p q (P t) (Q t) ∧ (F t).gas) := by
    by_cases h : Odd p ∧ Odd q ∧ 0 < d
    · have h₁ (i : Fin (d+1)) : Regular R (fun t => realCoeffs (F t).output.2.1 i) := by
        apply ((Regular.natCast _ q).mul (ha i.val)).congr
        intro t
        simp [realCoeffs,Data.output,F,weighted,Data.coeff]
      have h₂ (i : Fin (d+1)) : Regular R (fun t => realCoeffs (F t).output.2.2 i) := by
        apply ((Regular.natCast _ p).mul (hb i.val)).congr
        intro t
        simp [realCoeffs,Data.output,F,weighted,Data.coeff]
      have hgas : Disc R (fun t => fieldGas (F t).output) :=
        disc_decision .gas h.2.2 h₁ h₂
      apply (hrot.zip hgas And).congr
      exact fun t => propext (and_congr_right fun ht =>
        (Data.output_spec (hv t) ((Data.rotates_spec (hv t)).mpr ht) h.1 h.2.1).symm)
    · apply (Disc.const R False).congr
      intro t
      apply propext
      refine iff_of_false id ?_
      rintro ⟨ht,hg⟩
      have hw := (Data.rotates_spec (hv t)).mpr ht
      apply Data.even_reject (hv t) hw _ hg
      by_contra! he
      exact h ⟨Nat.not_even_iff_odd.mp he.1,Nat.not_even_iff_odd.mp he.2,
        (Data.degree_spec (hv t) hw).2⟩
  apply (hn.zip hu Or).congr
  intro t
  exact propext (by change (¬ _ ∧ (F t).gas ∨ _ ∧ (F t).gas) ↔ (F t).gas; tauto)

end PlanarHgas.QE
