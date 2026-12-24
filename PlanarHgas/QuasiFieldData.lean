import PlanarHgas.QuasiChartTest
import PlanarHgas.QuasiDecisions
import PlanarHgas.BitFields

/-! The executable tests and homogeneous output for a decoded weighted field. -/
namespace PlanarHgas.Quasi.Input

open BitWords GasInput

/-- The lists include all prescribed slots in increasing order of the x exponent. -/
structure Data where
  p : ℕ
  q : ℕ
  δ : ℕ
  left : List ℚ
  right : List ℚ

namespace Data

variable {h : Data} {d : ℕ}

def Valid (h : Data) : Prop :=
  0 < h.p ∧ 0 < h.q ∧ h.p.Coprime h.q ∧
    h.left.length = slots h.p h.q (h.p+h.δ) ∧
    h.right.length = slots h.p h.q (h.q+h.δ)

instance (h : Data) : Decidable h.Valid := by unfold Valid; infer_instance

def first (h : Data) := fromList h.p h.q (h.p+h.δ) h.left
def second (h : Data) := fromList h.p h.q (h.q+h.δ) h.right

def gas (h : Data) : Prop := GAS (field (value h.first) (value h.second))

theorem Valid.correct (hv : h.Valid) :
    Correct h.p h.q (h.p+h.δ) h.first ∧ Correct h.p h.q (h.q+h.δ) h.second := by
  obtain ⟨hp,hq,hc,hl,hr⟩ := hv
  exact ⟨fromList_correct hp hq hc hl,fromList_correct hp hq hc hr⟩

def angular (h : Data) := angularForm h.p h.q h.first h.second
def radial (h : Data) := radialForm h.p h.q h.first h.second

/-- The strict inequality 0 < 0 cannot hold on any angular zero. -/
def rotates (h : Data) := tests h.p h.angular []
def goodRays (h : Data) := tests h.p h.angular h.radial

theorem rotates_spec (hv : h.Valid) :
    h.rotates = true ↔ Rotating h.p h.q (value h.first) (value h.second) := by
  obtain ⟨hP,hQ⟩ := hv.correct
  have hz (x y : ℝ) : value [] x y = 0 := by simp [value]
  rw [rotates,angular,tests_spec hv.1 hv.2.1 hv.2.2.1 (angularForm_correct hP hQ)
    (show Correct h.p h.q 0 [] by simp [Correct]), angularForm_eq]
  simp [Rotating,hz,ne_eq]

theorem goodRays_spec (hv : h.Valid) (hr : h.rotates ≠ true) :
    h.gas ↔ h.goodRays = true := by
  obtain ⟨hP,hQ⟩ := hv.correct
  rw [gas,nonrotating_gas hv.1 hv.2.1 hP.weight hQ.weight
    (mt (rotates_spec hv).mpr hr),goodRays,angular,radial,
    tests_spec hv.1 hv.2.1 hv.2.2.1 (angularForm_correct hP hQ)
      (radialForm_correct hv.1 hv.2.1 hP hQ),angularForm_eq,radialForm_eq]

theorem even_reject (hv : h.Valid) (hr : h.rotates = true) (he : Even h.p ∨ Even h.q) :
    ¬h.gas := by
  obtain ⟨hP,hQ⟩ := hv.correct
  exact (even_weight_centre hv.1 hv.2.1 hv.2.2.1 he hP.weight hQ.weight
    ((rotates_spec hv).mp hr)).2.2

def degree (h : Data) := (h.p+h.q+h.δ)/(h.p*h.q)-1

/-- The chart variable is squared so each quadrant uses a sign test on all of ℝ. -/
theorem size_bounds (hv : h.Valid) (s t : ℚ) :
    h.degree ≤ h.left.length ∧
    (chart h.p s t h.angular).length ≤ 2*h.left.length+3 ∧
    (chart h.p s t h.radial).length ≤ 2*h.left.length+5 := by
  obtain ⟨hP,hQ⟩ := hv.correct
  obtain ⟨hp,hq,hc,hl,_⟩ := hv
  have hL : Nat.card (Positions h.p h.q ↑(h.p+h.δ)) ≤ h.left.length :=
    (slots_count hp hq hc _).le.trans hl.ge
  have ⟨ha,hb⟩ := degree_bounds hp hq hc hL
  refine ⟨rotating_degree_bound hp hq hc hL, ?_, ?_⟩
  · exact (chart_length hp hq (angularForm_correct hP hQ) s t).trans (by omega)
  · exact (chart_length hp hq (radialForm_correct hp hq hP hQ) s t).trans (by omega)

theorem degree_spec (hv : h.Valid) (hr : h.rotates = true) :
    h.p+h.q+h.δ = h.p*h.q*(h.degree+1) ∧ 0 < h.degree := by
  obtain ⟨hP,hQ⟩ := hv.correct
  obtain ⟨n,he,⟨m,hm⟩⟩ := rotating_degree hv.1 hv.2.1 hv.2.2.1 hP.weight hQ.weight
    ((rotates_spec hv).mp hr)
  have hp := hv.1
  have hq := hv.2.1
  have hn : n ≠ 0 := by intro hn; rw [hn,mul_zero] at he; omega
  rw [degree,he,Nat.mul_div_cancel_left _ (by positivity),
    Nat.sub_add_cancel (show 1 ≤ n by omega)]
  exact ⟨rfl, by omega⟩

def coeff (a : List ℚ) (i : Fin (d+1)) := a.reverse[i.val]?.getD 0

def output (h : Data) : FieldData :=
  ⟨h.degree,fun i => h.q * coeff h.left i,fun i => h.p * coeff h.right i⟩

private theorem dense_weight (a : Fin (d+1) → ℚ) :
    Homogeneous d (dense d (realCoeffs a)) := by
  apply Weight.sum Finset.univ (fun i : Fin (d+1) => d-i.val) (fun i => i.val) (realCoeffs a)
  intro i _
  simp only [one_mul,Nat.sub_add_cancel (show i.val ≤ d by omega)]

theorem positions {p q δ : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hd : p+q+δ = p*q*(d+1)) :
    (offset p q (p+δ) = 0 ∧ offset q p (p+δ) = p-1 ∧ slots p q (p+δ) = d+1) ∧
    (offset p q (q+δ) = q-1 ∧ offset q p (q+δ) = 0 ∧ slots p q (q+δ) = d+1) := by
  rw [Nat.mul_succ] at hd
  constructor
  · apply slots_of_weight hp hq hc hq (by omega)
    have : q*(p-1)+q = p*q := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp,mul_comm]
    rw [mul_zero]
    omega
  · apply slots_of_weight hp hq hc (by omega) hp
    have : p*(q-1)+p = p*q := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hq]
    rw [mul_zero]
    omega

noncomputable def reduction (hv : h.Valid) (hd : h.p+h.q+h.δ = h.p*h.q*(d+1)) :
    Reduction h.p h.q d (value h.first) (value h.second) where
  A := dense d (realCoeffs (coeff h.left))
  B := dense d (realCoeffs (coeff h.right))
  hA := dense_weight _
  hB := dense_weight _
  first := by
    obtain ⟨⟨ha,hb,hl⟩,_⟩ := positions hv.1 hv.2.1 hv.2.2.1 hd
    intro x y
    simpa [first,coeff,realCoeffs] using value_fromList ha hb (hv.2.2.2.1.trans hl) x y
  second := by
    obtain ⟨_,⟨ha,hb,hl⟩⟩ := positions hv.1 hv.2.1 hv.2.2.1 hd
    intro x y
    simpa [second,coeff,realCoeffs] using value_fromList ha hb (hv.2.2.2.2.trans hl) x y

theorem output_spec (hv : h.Valid) (hr : h.rotates = true) (hp : Odd h.p) (hq : Odd h.q) :
    h.gas ↔ fieldGas h.output := by
  obtain ⟨he,hd⟩ := degree_spec hv hr
  obtain ⟨hP,hQ⟩ := hv.correct
  rw [gas,((reduction hv he).rotating_odd_gas hp hq hd hP.weight hQ.weight
    ((rotates_spec hv).mp hr)).2]
  unfold fieldGas
  apply iff_of_eq
  congr 2 <;> funext x y <;>
    simp [Reduction.G₁, Reduction.G₂, reduction, output, realCoeffs, dense,Finset.mul_sum,mul_assoc] <;> rfl

end Data
end PlanarHgas.Quasi.Input
