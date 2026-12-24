import PlanarHgas.EmitListing
import PlanarHgas.InputChecks
import PlanarHgas.DenseDiv

/-! The checked interface takes the numerator first, as in validPair.
It accepts precisely valid integral pairs with square-free denominator. -/

namespace PlanarHgas.Slp.Emit
open Polynomial

theorem denominator_check (d : List ℤ) :
    DenseRat.separable (asRat d) = true ↔
      ((DenseRat.intPoly d).map (algebraMap ℤ ℂ)).Separable := by
  rw [DenseRat.separable_iff_complex, ← cast_intPoly, Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ)) (algebraMap ℤ ℂ)]

/-- Validate both hypotheses of the Newton construction before emitting
the oriented comparison. A failed check returns no program. -/
def checkedQuery (a d : List ℤ) (σ : ℤ) : Option (Σ m, Program m) :=
  if validPair a d && DenseRat.separable (asRat d) then some (denseQuery d a σ)
  else none

theorem checkedQuery_domain (a d : List ℤ) (σ : ℤ) :
    (checkedQuery a d σ).isSome = true ↔
      (input d a).valid ∧ ((DenseRat.intPoly d).map (algebraMap ℤ ℂ)).Separable := by
  simp [checkedQuery, Bool.and_eq_true, validPair_spec, denominator_check, input]

theorem checkedQuery_spec {a d : List ℤ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {p : Σ m, Program m} (h : checkedQuery a d σ = some p) :
    let N := gateBound (listBits d + listBits a)
    p.1 ≤ N ∧ listingBits (listing p.2) ≤ N * (4*N + 8) ∧
      (0 < (σ : ℝ) * (input d a).value ↔ p.2.positive) := by
  obtain ⟨hv, hs⟩ := (checkedQuery_domain a d σ).mp (by simp [h])
  have he : denseQuery d a σ = p := by
    unfold checkedQuery at h
    split at h
    · exact Option.some.inj h
    · contradiction
  subst p
  exact ⟨denseQuery_bound hv hs hσ, (denseListing_spec hv hs hσ).2.1,
    (denseQuery_spec hv hs hσ).2⟩

end PlanarHgas.Slp.Emit
