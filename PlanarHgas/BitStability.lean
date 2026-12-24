import PlanarHgas.BitZero

/-! Both directions between Lyapunov stability and strict negativity of
algebraic sums. Equality must be handled separately in each direction. -/
namespace PlanarHgas.BitWords
open DenseRat GasInput

def stabilitySum (h : FieldData) : Word :=
  match rotation h with
  | none => if raysStable h.2.1 h.2.2 then algBits (-1) [] else algBits 0 []
  | some (a,d) =>
    let ts := integralTerms a d
    if TraceTest.isZero 0 ts then algBits (-1) [] else algBits 0 ts

theorem stabilitySum_spec {h : FieldData} (hn : 0 < h.1) :
    Lyapunov (fieldOf h) ↔ algsum (stabilitySum h) := by
  cases hr : rotation h with
  | none =>
    have ha := (hasRay_iff_angular h.2.1 h.2.2).mpr ((rotation_none h).mp hr)
    rw [fieldOf,← raysStable_spec _ _ hn ha,stabilitySum,hr]
    dsimp only
    split <;> simp_all [algsum_algBits,AlgSum.accepts,value_nil]
  | some p =>
    obtain ⟨a,d⟩ := p
    obtain ⟨hv,hl,_⟩ := rotation_some hr
    rw [hl,stabilitySum,hr]
    dsimp only
    split
    · rename_i he
      simp [(integralZero_spec hv).mp he,algsum_algBits,AlgSum.accepts,value_nil]
    · rename_i he
      rw [algsum_algBits,← integralTerms_spec,IntegralInput.accepts,and_iff_right hv]
      exact ⟨fun h => lt_of_le_of_ne h (Ne.symm (mt (integralZero_spec hv).mpr he)), le_of_lt⟩

def hlsToAlg (w : Word) : Word :=
  match readField w with
  | none => algBits 0 []
  | some h => stabilitySum h

theorem hlsToAlg_spec (w : Word) : hls w ↔ algsum (hlsToAlg w) := by
  cases he : readField w with
  | none => simp [hls,hlsToAlg,he,algsum_algBits,AlgSum.accepts,value_nil]
  | some h =>
    simp only [hls,hlsToAlg,he,Option.some.injEq,exists_eq_left']
    exact stabilitySum_spec (readField_size he).1

theorem hls_fieldBits {h : FieldData} (hn : 0 < h.1) :
    hls (fieldBits h) ↔ Lyapunov (fieldOf h) := by
  simp [hls,readField_fieldBits hn]

theorem algToGas_weak {b : ℚ} {ts : List Summand} {x : ℝ}
    (hx : (algInput b ts).hasValue x) :
    hls (algToGas (algBits b ts)) ↔ x ≤ 0 := by
  obtain ⟨hv,_,he,_⟩ := selectedIntegral_spec b ts
  generalize ha : algIntegral selectDisk b ts = p at *
  obtain ⟨a,d⟩ := p
  obtain ⟨hn,_,_,_,_,hl,_⟩ := IntegralField.reduce_valid hv
  have hp : 0 < (IntegralField.reduce a d).1 := by rw [hn]; exact Nat.succ_pos _
  simp only [algToGas,algToIntegral,readAlg_algBits,ha,integralToGas,readPair_pairBits]
  rw [hls_fieldBits hp]
  refine hl.trans ?_
  rw [he _ hx,neg_mul,neg_nonneg]
  exact ⟨fun h => le_of_not_gt (fun hpos => h.not_gt (mul_pos Real.pi_pos hpos)),
    mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le⟩

def unstable := algToGas (algBits 1 [])

theorem unstable_reject : ¬ hls unstable := by
  rw [unstable,algToGas_weak ((value_nil 1 _).mpr rfl)]
  norm_num

def algToHls (w : Word) : Word :=
  match readAlg w with
  | none => unstable
  | some (b,ts) =>
    if checks ts && !TraceTest.isZero b ts then algToGas (algBits b ts) else unstable

theorem algToHls_spec (w : Word) : algsum w ↔ hls (algToHls w) := by
  cases he : readAlg w with
  | none => simp [algsum,algToHls,he,unstable_reject]
  | some p =>
    obtain ⟨b,ts⟩ := p
    simp only [algsum,algToHls,he,Option.some.injEq,exists_eq_left']
    by_cases hv : checks ts = true
    · obtain ⟨x,hx⟩ := (checks_iff b ts).mp hv
      rw [AlgSum.accepts_iff hx]
      by_cases hz : TraceTest.isZero b ts = true
      · have hx0 := AlgSum.unique hx ((TraceTest.isZero_spec b ts).mp hz)
        simp [hz,hx0,unstable_reject]
      · have hx0 : x ≠ 0 := fun h => hz ((TraceTest.isZero_spec b ts).mpr (h ▸ hx))
        have hz' : TraceTest.isZero b ts = false := by simpa using hz
        simp only [hv,hz',Bool.not_false,Bool.and_self,if_true,algToGas_weak hx]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hx0⟩
    · have hh : ¬ (algInput b ts).accepts := by
        rintro ⟨x,_,hx⟩
        exact hv ((checks_iff b ts).mpr ⟨x,hx⟩)
      simp [hv,hh,unstable_reject]

end PlanarHgas.BitWords
