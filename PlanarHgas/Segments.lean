import PlanarHgas.Flow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! One-sided derivatives at both endpoints and uniqueness of finite solution segments. -/
namespace PlanarHgas
open Set Filter Topology
abbrev Plane := ℝ × ℝ
abbrev Component := ℝ → ℝ → ℝ
def field (P Q : Component) (z : Plane) : Plane := (P z.1 z.2, Q z.1 z.2)

/-- Solution on [0,T]. The equation is imposed only in the interior. -/
def Segment (V : Plane → Plane) (z : ℝ → Plane) (T : ℝ) :=
  ContinuousOn z (Icc 0 T) ∧ ∀ t ∈ Ioo 0 T, HasDerivAt z (V (z t)) t

variable {P Q : Component} {V : Plane → Plane} {z w : ℝ → Plane} {S T t : ℝ}

theorem Solves.segment {x y : ℝ → ℝ} (h : Solves P Q x y T) :
    Segment (field P Q) (fun u => (x u, y u)) T := by
  refine ⟨h.1.prodMk h.2.1, ?_⟩
  intro u hu
  exact (h.2.2 u hu).1.prodMk (h.2.2 u hu).2

theorem Segment.solves (h : Segment (field P Q) z T) :
    Solves P Q (fun u => (z u).1) (fun u => (z u).2) T := by
  refine ⟨h.1.fst, h.1.snd, ?_⟩
  intro u hu
  have dx := hasFDerivAt_fst.comp_hasDerivAt u (h.2 u hu)
  have dy := hasFDerivAt_snd.comp_hasDerivAt u (h.2 u hu)
  exact ⟨dx, dy⟩

theorem Segment.shorter (h : Segment V z T) (hs : S ≤ T) : Segment V z S :=
  ⟨h.1.mono (Icc_subset_Icc_right hs), fun u hu => h.2 u (Ioo_subset_Ioo_right hs hu)⟩

-- Along either approach from the interior, the derivative converges to the field value.
private theorem Segment.deriv_limit (h : Segment V z T) (hV : Continuous V) (ht : t ∈ Icc 0 T)
    {s : Set ℝ} (hs : Ioo 0 T ∈ 𝓝[s] t) :
    Tendsto (deriv z) (𝓝[s] t) (𝓝 (V (z t))) := by
  have hle : 𝓝[s] t ≤ 𝓝[Icc 0 T] t :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hs Ioo_subset_Icc_self))
  have hc := hV.continuousAt.comp_continuousWithinAt (h.1 t ht)
  apply (hc.tendsto.mono_left hle).congr'
  exact mem_of_superset hs fun u hu => (h.2 u hu).deriv.symm

theorem Segment.start (h : Segment V z T) (hV : Continuous V) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt z (V (z t)) (Ici t) t := by
  have ht' := Ico_subset_Icc_self ht
  have hs := Ioo_mem_nhdsGT_of_mem ht
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun u hu => (h.2 u hu).differentiableAt.differentiableWithinAt)
    ((h.1 t ht').mono Ioo_subset_Icc_self) hs (h.deriv_limit hV ht' hs)

theorem Segment.finish (h : Segment V z T) (hV : Continuous V) (ht : t ∈ Ioc 0 T) :
    HasDerivWithinAt z (V (z t)) (Iic t) t := by
  have ht' := Ioc_subset_Icc_self ht
  have hs := Ioo_mem_nhdsLT_of_mem ht
  exact hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun u hu => (h.2 u hu).differentiableAt.differentiableWithinAt)
    ((h.1 t ht').mono Ioo_subset_Icc_self) hs (h.deriv_limit hV ht' hs)

/-- Agreement at either endpoint determines the segment, since V is Lipschitz
on the compact union of the two images. -/
theorem Segment.unique (hz : Segment V z T) (hw : Segment V w T) (hV : ContDiff ℝ 1 V)
    (he : z 0 = w 0 ∨ z T = w T) : EqOn z w (Icc 0 T) := by
  let s := z '' Icc 0 T ∪ w '' Icc 0 T
  have hs : IsCompact s := (isCompact_Icc.image_of_continuousOn hz.1).union
    (isCompact_Icc.image_of_continuousOn hw.1)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
    hV.locallyLipschitz.locallyLipschitzOn
  have hzs (u : ℝ) (hu : u ∈ Icc 0 T) : z u ∈ s := Or.inl (mem_image_of_mem z hu)
  have hws (u : ℝ) (hu : u ∈ Icc 0 T) : w u ∈ s := Or.inr (mem_image_of_mem w hu)
  rcases he with h | h
  · exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => s)
      (fun _ _ => hK) hz.1 (fun _ => hz.start hV.continuous)
      (fun u hu => hzs u (Ico_subset_Icc_self hu)) hw.1 (fun _ => hw.start hV.continuous)
      (fun u hu => hws u (Ico_subset_Icc_self hu)) h
  · exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => V) (s := fun _ => s)
      (fun _ _ => hK) hz.1 (fun _ => hz.finish hV.continuous)
      (fun u hu => hzs u (Ioc_subset_Icc_self hu)) hw.1 (fun _ => hw.finish hV.continuous)
      (fun u hu => hws u (Ioc_subset_Icc_self hu)) h

theorem Segment.const {p : Plane} (hp : V p = 0) (T : ℝ) : Segment V (fun _ => p) T := by
  refine ⟨continuousOn_const, ?_⟩
  intro u _
  rw [hp]
  exact hasDerivAt_const u p

theorem Segment.ne_zero (hz : Segment V z T) (hV : ContDiff ℝ 1 V) (h0 : V 0 = 0)
    (hn : z 0 ≠ 0) (ht : t ∈ Icc 0 T) : z t ≠ 0 := by
  intro he
  have eq := (hz.shorter ht.2).unique (Segment.const h0 t) hV (Or.inr he)
  exact hn (eq (left_mem_Icc.mpr ht.1))

end PlanarHgas
