import PlanarHgas.QuinticData

/-! The affine chart and exact coefficient sizes of the degree-17
integer field for the quintic comparison. -/

namespace PlanarHgas.Quintic

theorem P_chart (t : ℝ) : P 1 t = (1+t^2)*A t - t*D t := by
  norm_num [P,dense,a,Fin.sum_univ_succ,A,D]
  ring

theorem Q_chart (t : ℝ) : Q 1 t = D t + t*((1+t^2)*A t) := by
  norm_num [Q,dense,b,Fin.sum_univ_succ,A,D]
  ring

theorem P_vertical : P 0 1 ≠ 0 := by
  norm_num [P,dense,a,Fin.sum_univ_succ]

theorem coefficient_bound :
    ∀ i : Fin 18, |a i| ≤ 2145195028000 ∧ |b i| ≤ 2145195028000 := by
  decide

/-- Both lists attain the same maximum, at exponents 10 and 11 of y. -/
theorem max_coefficient :
    IsGreatest (Set.range (fun i => |a i|)) 2145195028000 ∧
    IsGreatest (Set.range (fun i => |b i|)) 2145195028000 := by
  constructor
  · exact ⟨⟨10,by decide⟩,by rintro _ ⟨i,rfl⟩; exact (coefficient_bound i).1⟩
  · exact ⟨⟨11,by decide⟩,by rintro _ ⟨i,rfl⟩; exact (coefficient_bound i).2⟩

theorem coefficient_bits :
    (2:ℤ)^40 ≤ 2145195028000 ∧ (2145195028000:ℤ) < 2^41 := by
  norm_num

end PlanarHgas.Quintic
