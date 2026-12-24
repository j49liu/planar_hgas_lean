import PlanarHgas.ThresholdExamples

/-! Certified decimal approximations in Example 7.9. -/

namespace PlanarHgas

theorem quintic_rounding {α : ℝ} (h : quinticLabel.represents α) :
    -1167304/1000000 < α ∧ α < -1167303/1000000 ∧
    |α - (-1.1673)| < 0.00005 ∧ |(α + 7/6) - (-0.00064)| < 0.000005 := by
  have he : quinticValue α = 0 := by
    simpa [quinticValue,quinticLabel] using h.2.2.2.1
  have hc : Continuous quinticValue := by unfold quinticValue; fun_prop
  have hz : (0 : ℝ) ∈ Set.Ioo (quinticValue (-1167304/1000000)) (quinticValue (-1167303/1000000)) := by
    constructor <;> norm_num [quinticValue]
  obtain ⟨z,⟨hl,hu⟩,he'⟩ := intermediate_value_Ioo
    (by norm_num : (-1167304/1000000:ℝ) ≤ -1167303/1000000) hc.continuousOn hz
  rw [quintic_unique_real_root.unique he he']
  refine ⟨hl,hu,?_,?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

end PlanarHgas
