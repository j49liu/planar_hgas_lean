import PlanarHgas.MinpolySearch
import PlanarHgas.BitReverse
import PlanarHgas.BitDynamics

/-! Exact equality of algebraic sums and the centre test on binary inputs. -/
namespace PlanarHgas.BitWords
open DenseRat GasInput

def algZero (w : Word) : Bool :=
  match readAlg w with
  | none => false
  | some (b,ts) => TraceTest.isZero b ts

theorem algZero_spec (w : Word) :
    algZero w = true ↔ ∃ s, readAlg w = some s ∧ (algInput s.1 s.2).hasValue 0 := by
  cases he : readAlg w with
  | none => simp [algZero,he]
  | some s =>
    obtain ⟨b,ts⟩ := s
    simp [algZero,he,TraceTest.isZero_spec]

theorem integralZero_spec {a d : List ℤ} (hv : (pair (a,d)).valid) :
    TraceTest.isZero 0 (integralTerms a d) = true ↔ (pair (a,d)).value = 0 := by
  obtain ⟨x,hx,he,_⟩ := integralTerms_valid hv
  rw [TraceTest.isZero_spec,he]
  simp only [mul_eq_zero,neg_eq_zero,Real.pi_ne_zero,OfNat.ofNat_ne_zero,false_or]
  exact ⟨AlgSum.unique hx,fun h => h ▸ hx⟩

def fieldCentre (h : FieldData) : Bool :=
  match rotation h with
  | none => false
  | some (a,d) => TraceTest.isZero 0 (integralTerms a d)

theorem fieldCentre_spec {h : FieldData} (hn : 0 < h.1) :
    fieldCentre h = true ↔ Centre (fieldOf h) := by
  cases hr : rotation h with
  | none => simp [fieldCentre,hr,no_centre_of_none hn hr]
  | some p =>
    obtain ⟨a,d⟩ := p
    obtain ⟨hv,_,hc⟩ := rotation_some hr
    rw [fieldCentre,hr,hc]
    exact integralZero_spec hv

def decideCentre (w : Word) : Bool := (readField w).any fieldCentre

theorem decideCentre_spec (w : Word) : decideCentre w = true ↔ centre w := by
  cases he : readField w with
  | none => simp [decideCentre,centre,he]
  | some h =>
    simp [decideCentre,centre,he,fieldCentre_spec (readField_size he).1]

end PlanarHgas.BitWords
