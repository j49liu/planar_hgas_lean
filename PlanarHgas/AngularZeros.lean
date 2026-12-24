import PlanarHgas.Lyapunov
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Finiteness of the nontrivial angular zero set in Section 3. -/

namespace PlanarHgas
open Real Set

/-- Any compact interval contains only finitely many angular equilibria
unless the angular rate vanishes identically. No multiplicity condition
is needed. -/
theorem angular_zeros_finite {d : ℕ} {a b : Fin (d+1) → ℝ}
    (hn : angular (dense d a) (dense d b) ≠ 0) (l r : ℝ) :
    {θ ∈ Icc l r | angular (dense d a) (dense d b) θ = 0}.Finite := by
  let Ω := angular (dense d a) (dense d b)
  have ha : AnalyticOnNhd ℝ Ω univ := fun θ _ =>
    (analyticAt_cos.mul (dense_analytic _ b θ)).sub (analyticAt_sin.mul (dense_analytic _ a θ))
  by_contra hinf
  obtain ⟨x,_,hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    isCompact_Icc (sep_subset (Icc l r) _)
  have he := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ x) ((accPt_iff_frequently_nhdsNE.mp hx).mono (fun _ h => h.2))
  exact hn (funext fun θ => he (mem_univ θ))

/-- One representative per direction, in the half-open interval [0, 2π). -/
theorem angular_zeros_one_turn {d : ℕ} {a b : Fin (d+1) → ℝ}
    (hn : angular (dense d a) (dense d b) ≠ 0) :
    {θ ∈ Ico 0 (2*π) | angular (dense d a) (dense d b) θ = 0}.Finite :=
  (angular_zeros_finite hn 0 (2*π)).subset fun _ h => ⟨Ico_subset_Icc_self h.1, h.2⟩

end PlanarHgas
