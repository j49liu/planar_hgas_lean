import PlanarHgas.QEComplex
import PlanarHgas.QEProjection
import PlanarHgas.FactorTests

/-! Finite coordinate witnesses for the three rotating decisions. -/
namespace PlanarHgas.QE
open Polynomial Sturm
noncomputable section
variable {A : Type} {R : Subring (A → ℝ)} {d n : ℕ}

inductive Question where
  | gas | stable | centre

def Question.holds : Question → (Plane → Plane) → Prop
  | .gas => GAS
  | .stable => Lyapunov
  | .centre => Centre

def Question.accept : Question → ℤ → Prop
  | .gas => (· = 1)
  | .stable => (· ≠ -1)
  | .centre => (· = 0)

/-- The same vector stores the coefficients of U and W, including a
slot for the leading coefficient of U. -/
abbrev WitnessIndex (n : ℕ) := Bool × Fin (n+1)

def readPoly (v : WitnessIndex n → ℂ) (b : Bool) : ℂ[X] :=
  ∑ i : Fin (n+1), C (v (b,i)) * X^i.val

theorem readPoly_coeff (f : Bool → ℂ[X]) (b : Bool) (h : (f b).natDegree ≤ n) :
    readPoly (n := n) (fun j => (f j.1).coeff j.2.val) b = f b := by
  rw [readPoly, Fin.sum_univ_eq_sum_range (fun i => C ((f b).coeff i) * X ^ i)]
  exact ((f b).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h)).symm

theorem readPoly_family (R : Subring (A → ℝ)) (n : ℕ) (b : Bool) :
    CFamily (extendComplexVec R (WitnessIndex n)) (fun z => readPoly z.2 b) := by
  unfold readPoly
  refine CFamily.sum (R := extendComplexVec R (WitnessIndex n)) (ι := Fin (n+1)) Finset.univ (fun i z => C (z.2 (b,i)) * X^i.val) ?_
  intro i
  have hc : CRegular (extendComplexVec R (WitnessIndex n)) (fun z => z.2 (b,i)) :=
    ⟨.of_mem (extendComplexVec_re R _),.of_mem (extendComplexVec_im R _)⟩
  exact (CFamily.constant hc).mul (.Xpow _ _)

def hasWitness (m : Question) (a b : Fin (d+1) → ℝ) :=
  ∃ v : WitnessIndex ((d+3)/2) → ℂ,
    FactorWitness a b (readPoly v false) (readPoly v true) ∧
    m.accept (sgn (factorSign a b (readPoly v true)))

theorem rotating_witness (m : Question) (hd : Odd d) (a b : Fin (d+1) → ℝ)
    (hne : ∀ θ, angular (dense d a) (dense d b) θ ≠ 0) :
    m.holds (field (dense d a) (dense d b)) ↔ hasWitness m a b := by
  obtain ⟨⟨U,W,hw⟩,ht⟩ := factor_tests a b hd hne
  have iff_sign (P Q : ℂ[X]) (hp : FactorWitness a b P Q) :
      m.holds (field (dense d a) (dense d b)) ↔ m.accept (sgn (factorSign a b Q)) := by
    obtain ⟨hg,hl,hc⟩ := ht P Q hp
    cases m with
    | gas => exact hg.trans (positive_iff _)
    | stable => exact hl.trans (not_lt.symm.trans (not_congr (negative_iff _)))
    | centre => exact hc.trans (zero_iff _)
  constructor
  · intro h
    let f := fun c : Bool => if c then W else U
    let v := fun j : WitnessIndex ((d+3)/2) => (f j.1).coeff j.2.val
    have hu : readPoly v false = U := readPoly_coeff f false hw.2.1.le
    have hq : readPoly v true = W := readPoly_coeff f true hw.2.2.2.1.le
    refine ⟨v,?_⟩
    rw [hu,hq]
    exact ⟨hw,(iff_sign U W hw).mp h⟩
  · rintro ⟨v,hv,hs⟩
    exact (iff_sign _ _ hv).mpr hs

end
end PlanarHgas.QE
