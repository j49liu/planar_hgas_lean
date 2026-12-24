import PlanarHgas.HermiteWord
import Mathlib.Tactic.FunProp

/-! The bounds are literal polynomials with natural coefficients.
Compositional proofs avoid expanding their high-degree products. -/

namespace PlanarHgas.DenseRat.Binary

open Polynomial BitWords Elimination LongDivision

@[fun_prop] def Poly (f : ℕ → ℕ) : Prop := ∃ p : ℕ[X], ∀ n, f n = p.eval n

variable {f g h : ℕ → ℕ}

@[fun_prop] theorem Poly.id : Poly fun n => n := ⟨X,fun _ => (eval_X).symm⟩
@[fun_prop] theorem Poly.const (c : ℕ) : Poly fun _ => c := ⟨C c,fun _ => (eval_C).symm⟩

@[fun_prop] theorem Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun _ => by simp only [eval_add,hp,hq]⟩

@[fun_prop] theorem Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun _ => by simp only [eval_mul,hp,hq]⟩

@[fun_prop] theorem Poly.pow (hf : Poly f) (k : ℕ) : Poly (fun n => f n ^ k) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^k,fun _ => by simp only [eval_pow,hp]⟩

@[fun_prop] theorem Poly.comp (hf : Poly f) (hg : Poly g) : Poly (fun n => f (g n)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p.comp q,fun _ => by simp only [eval_comp,hp,hq]⟩

@[fun_prop] theorem Poly.succ (hf : Poly f) : Poly (fun n => (f n).succ) :=
  hf.add (Poly.const 1)

@[fun_prop] theorem wordCost_poly : Poly wordCost := by unfold wordCost; fun_prop

@[fun_prop] theorem scalarCost_poly : Poly scalarCost := by
  unfold scalarCost
  try dsimp only
  fun_prop

@[fun_prop] theorem growth_poly : Poly growth := by
  unfold growth mulBits
  try dsimp only
  fun_prop

@[fun_prop] theorem visitBound_poly : Poly visitBound := by
  unfold visitBound listCost
  try dsimp only
  fun_prop

@[fun_prop] theorem remBits_poly (hf : Poly f) (hg : Poly g) :
    Poly (fun n => remBits (f n) (g n)) := by
  unfold remBits Remainder.chainBits Remainder.stageBits Remainder.minorHeight
  try dsimp only
  fun_prop

@[fun_prop] theorem divisionWidth_poly : Poly divisionWidth := by
  unfold divisionWidth rowWidth partialWidth divisionBits rowCost inputCost
  try dsimp only
  fun_prop

@[fun_prop] theorem divisionBound_poly : Poly divisionBound := by
  unfold divisionBound divisionCharge
  fun_prop

@[fun_prop] theorem gcdWidth_poly : Poly gcdWidth := by
  unfold gcdWidth
  fun_prop

@[fun_prop] theorem gcdBound_poly : Poly gcdBound := by
  unfold gcdBound gcdStep
  fun_prop

@[fun_prop] theorem clearWidth_poly : Poly clearWidth := by unfold clearWidth; fun_prop

@[fun_prop] theorem primitiveCost_poly : Poly primitiveCost := by
  unfold primitiveCost targetCost solveCost operatorCost
  fun_prop

@[fun_prop] theorem reducedCost_poly : Poly reducedCost := by unfold reducedCost; fun_prop

@[fun_prop] theorem residualWidth_poly : Poly residualWidth := by
  unfold residualWidth
  fun_prop

@[fun_prop] theorem finishWidth_poly : Poly finishWidth := by unfold finishWidth; fun_prop

@[fun_prop] theorem clearSlots_poly : Poly clearSlots := by unfold clearSlots; fun_prop

@[fun_prop] theorem encodedLimit_poly : Poly encodedLimit := by
  unfold encodedLimit GasInput.integralCost
  dsimp only
  fun_prop

@[fun_prop] theorem finishCost_poly : Poly finishCost := by
  unfold finishCost clearCost
  fun_prop

@[fun_prop] theorem splitWidth_poly : Poly splitWidth := by unfold splitWidth; fun_prop

@[fun_prop] theorem eliminationBits_poly (hf : Poly f) (hg : Poly g) :
    Poly (fun n => eliminationBits (f n) (g n)) := by
  unfold eliminationBits workBits projectedBits argumentBits sumBits solutionBits
  fun_prop

@[fun_prop] theorem systemBits_poly (hf : Poly f) (hg : Poly g) :
    Poly (fun n => systemBits (f n) (g n)) := by
  unfold systemBits columnBits dividendBits productBits initialBits factorBits solutionBits mulBits
  dsimp only
  fun_prop

@[fun_prop] theorem systemWidth_poly : Poly systemWidth := by unfold systemWidth; fun_prop

@[fun_prop] theorem hermiteCost_poly : Poly hermiteCost := by unfold hermiteCost; fun_prop

@[fun_prop] theorem hermiteOutput_poly : Poly hermiteOutput := by unfold hermiteOutput; fun_prop

@[fun_prop] theorem frameCost_poly : Poly frameCost := by unfold frameCost; fun_prop

theorem wordBound_poly : Poly wordBound := by unfold wordBound; fun_prop

/-- One fixed polynomial in the length of the raw input bounds the charge
on all words, including inputs rejected before or after decoding. -/
theorem hermite_polynomial :
    ∃ p : ℕ[X], ∀ w : Word, (runWord w).2 ≤ p.eval w.length := by
  obtain ⟨p,hp⟩ := wordBound_poly
  exact ⟨p,fun w => (runWord_bound w).trans_eq (hp _)⟩

end PlanarHgas.DenseRat.Binary
