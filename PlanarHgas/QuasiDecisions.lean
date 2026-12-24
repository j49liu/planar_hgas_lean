import PlanarHgas.QuasiCriterion
import PlanarHgas.QuasiPeriodic
import PlanarHgas.QuasiPullback
import PlanarHgas.FactorChart

/-! The two parity branches of the weighted stability test. -/
namespace PlanarHgas.Quasi
open Real

variable {p q δ d : ℕ} {P Q : Component}

theorem even_weight_centre (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (he : Even p ∨ Even q) (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (hr : Rotating p q P Q) :
    (∀ z : Plane, z ≠ 0 → PeriodicOrbit (field P Q) z) ∧
    Centre (field P Q) ∧ ¬ GAS (field P Q) := by
  obtain ⟨u,v,L,h,pu,pv,cover⟩ := exists_covering_turn hp hq
  have lift := polar_lift hp hq hP hQ h cover
  have hi := even_turn_zero hp hq hc he hP hQ hr h
  have hper (z : Plane) (hz : z ≠ 0) :=
    periodic_of_zero_turn hp hq hP hQ lift h pu pv hr hi hz
  have h0 : field P Q 0 = 0 := by
    have h₁ : P 0 0 = 0 := by
      simpa [zero_pow hp.ne',zero_pow hq.ne',zero_pow (show p + δ ≠ 0 by omega)]
        using hP.scale 0 0 0
    have h₂ : Q 0 0 = 0 := by
      simpa [zero_pow hp.ne',zero_pow hq.ne',zero_pow (show q + δ ≠ 0 by omega)]
        using hQ.scale 0 0 0
    exact Prod.ext h₁ h₂
  have hn : ((1,0) : Plane) ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst e)
  exact ⟨hper,⟨h0,1,zero_lt_one,fun z hz _ => hper z hz⟩,
    (hper _ hn).not_gas (hP.smooth.prodMk hQ.smooth) hn⟩

namespace Reduction

variable (B : Reduction p q d P Q)

theorem angular_ne_iff (hp : Odd p) (hq : Odd q) :
    Rotating p q P Q ↔ ∀ t, PlanarHgas.angular B.G₁ B.G₂ t ≠ 0 := by
  rw [B.rotating_iff hp hq]
  refine ⟨fun hr t => hr _ _ (cos_sq_add_sin_sq t), fun hr x y h => ?_⟩
  obtain ⟨t,rfl,rfl⟩ := unit_coordinates h
  exact hr t

/-- For odd weights the rotating criterion agrees with that of G.
With stationary angles the same is true when none lies on an axis. -/
theorem odd_gas (hp : Odd p) (hq : Odd q) (hd : 0 < d)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (haxes : ∀ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 → B.Kcirc X Y = 0 → X ≠ 0 ∧ Y ≠ 0) :
    GAS (field P Q) ↔ GAS (field B.G₁ B.G₂) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨hg,hf⟩ := B.homogeneous
  rw [gas_iff_polar_test (Homogeneous.scale hg) (Homogeneous.scale hf) hg.smooth hf.smooth]
  by_cases hr : Rotating p q P Q
  · have hn := (B.angular_ne_iff hp hq).mp hr
    obtain ⟨u,v,T,h,_,_,he⟩ := rotating_gas hp.pos hq.pos hP hQ hr
    rw [or_iff_right (fun hz => (not_exists.mpr hn) hz.1), and_iff_right hn, he]
    exact B.odd_integral_neg hp hq hr h
  · have hn := mt (B.angular_ne_iff hp hq).mpr hr
    have hex : ∃ t, PlanarHgas.angular B.G₁ B.G₂ t = 0 := by push Not at hn; exact hn
    rw [nonrotating_gas hp.pos hq.pos hP hQ hr, B.ray_test_iff hp hq haxes,
      or_iff_left (fun h => hn h.1), and_iff_right hex]
    refine ⟨fun H t => H _ _ (cos_sq_add_sin_sq t), fun H x y h => ?_⟩
    obtain ⟨t,rfl,rfl⟩ := unit_coordinates h
    exact H t

theorem rotating_odd_gas (hp : Odd p) (hq : Odd q) (hd : 0 < d)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (hr : Rotating p q P Q) :
    (∀ t, PlanarHgas.angular B.G₁ B.G₂ t ≠ 0) ∧ (GAS (field P Q) ↔ GAS (field B.G₁ B.G₂)) :=
  ⟨(B.angular_ne_iff hp hq).mp hr, B.odd_gas hp hq hd hP hQ
    (fun X Y hs hz => (B.odd_rotating hp hq hr X Y hs hz).elim)⟩

end Reduction

theorem odd_weight_reduction (hp : Odd p) (hq : Odd q) (hc : p.Coprime q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (hr : Rotating p q P Q) :
    ∃ (d : ℕ) (B : Reduction p q d P Q), Odd d ∧
      (∀ t, angular B.G₁ B.G₂ t ≠ 0) ∧
      (GAS (field P Q) ↔ GAS (field B.G₁ B.G₂)) := by
  obtain ⟨_,_,_,hd,B,_⟩ := rotating_form hp.pos hq.pos hc hP hQ hr
  exact ⟨_,B,hd,B.rotating_odd_gas hp hq hd.pos hP hQ hr⟩

end PlanarHgas.Quasi
