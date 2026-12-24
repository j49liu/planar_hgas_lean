import PlanarHgas.Scaling
import PlanarHgas.Lyapunov
import PlanarHgas.Centre

/-! A stable homogeneous field is forward complete. In the absence of
invariant rays a centre is exactly a stable nonattracting origin. -/
namespace PlanarHgas
open Filter Topology

variable {V : Plane → Plane} {k : ℕ}

theorem Lyapunov.complete_of_scales (h : Lyapunov V) (hd : ContDiff ℝ 1 V)
    (hv : Scales V k) : ForwardComplete V := by
  obtain ⟨δ,hδ,e⟩ := h 1 one_pos
  intro p t ht
  let s := δ / (2*‖p‖+1)
  have hs : 0 < s := by unfold s; positivity
  have hp : length2 (s • p) < δ := by
    apply (length2_le _).trans_lt
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    have he : s * (2*‖p‖+1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  have hfull := lifetime_of_bounded hd (p := s • p) (B := 1)
    (fun u hu => (norm_le_length2 _).trans (e _ hp u hu).le)
  have ht' := hfull (s⁻¹^k*t) (by positivity)
  simpa [inv_smul_smul₀ hs.ne'] using hv.lifetime (inv_pos.mpr hs) ht'

def LocallyAttracts (V : Plane → Plane) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ p, ‖p‖ < δ → Tendsto (trajectory V p) atTop (𝓝 0)


theorem gas_iff_stable_local (hd : ContDiff ℝ 1 V) (hv : Scales V k) :
    GAS V ↔ Lyapunov V ∧ LocallyAttracts V := by
  refine ⟨fun h => ⟨h.1,1,one_pos,fun p _ => h.2.2 p⟩,?_⟩
  rintro ⟨hs,δ,hδ,h⟩
  have hc := hs.complete_of_scales hd hv
  have ha := (local_iff_global_attraction hd hv).mp
    ⟨δ,hδ,fun p hp => ⟨hc p,h p hp⟩⟩
  exact ⟨hs,hc,fun p => (ha p).2⟩

theorem dense_scales {d : ℕ} (hd : 0 < d) (a b : Fin (d+1) → ℝ) :
    Scales (field (dense d a) (dense d b)) (d-1) := by
  intro r _ p
  rw [Nat.sub_add_cancel hd]
  exact Prod.ext (dense_homogeneous _ _ r p.1 p.2) (dense_homogeneous _ _ r p.1 p.2)

theorem dense_rotating_centre_iff {d : ℕ} (hd : 0 < d) (a b : Fin (d+1) → ℝ)
    (h : ∀ θ, angular (dense d a) (dense d b) θ ≠ 0) :
    let V := field (dense d a) (dense d b)
    Centre V ↔ Lyapunov V ∧ ¬LocallyAttracts V := by
  let V := field (dense d a) (dense d b)
  have hv : ContDiff ℝ 1 V := (dense_smooth d a).prodMk (dense_smooth d b)
  have hgt := gas_iff_stable_local hv (dense_scales hd a b)
  have hc := dense_centre_iff hd a b
  have hs := dense_lyapunov_iff hd a b
  have hg := dense_gas_iff hd a b
  have hn : ¬∃ θ, angular (dense d a) (dense d b) θ = 0 := not_exists.mpr h
  simp only [hn,false_and,false_or,and_iff_right h] at hc hs hg
  change Centre V ↔ Lyapunov V ∧ ¬LocallyAttracts V
  have he : Lyapunov V ∧ ¬LocallyAttracts V ↔ Lyapunov V ∧ ¬GAS V := by
    rw [hgt]
    tauto
  rw [he,hc,hs,hg,not_lt]
  exact le_antisymm_iff

end PlanarHgas
