import PlanarHgas.QuinticExpansion

/-! Minimality of the two positive scale factors in the quintic example. -/

namespace PlanarHgas.Quintic

def numer : Fin 15 → ℤ :=
  ![-159595388755,0,-650589041728,0,-817873333473,0,69117347500,0,1087536028000,
    0,1057659000000,0,434120000000,0,68000000000]

def denom : Fin 17 → ℤ :=
  ![19963711849,0,149981976047,0,487992977047,0,899934193349,0,1030608800500,
    0,751659320000,0,341410000000,0,88400000000,0,10000000000]

theorem coeffs (t : ℝ) :
    (∑ i : Fin 15, (numer i : ℝ) * t^i.val) = A t ∧
    (∑ i : Fin 17, (denom i : ℝ) * t^i.val) = D t ∧ denom 16 ≠ 0 := by
  refine ⟨?_,?_,by decide⟩
  · norm_num [Fin.sum_univ_succ,numer,A]
    ring
  · norm_num [Fin.sum_univ_succ,denom,D]
    ring

/-- Multiplication by d clears every coefficient cᵢ/k. -/
def Clears {n : ℕ} (c : Fin n → ℤ) (k d : ℤ) : Prop :=
  ∀ i, k ∣ d * c i

private theorem clears_multiple {n : ℕ} {c : Fin n → ℤ} {k d : ℤ} (h : k ∣ d) :
    Clears c k d := fun _ => dvd_mul_of_dvd_left h _

theorem numerator_scale (d : ℤ) : Clears numer (12 * 10^10) d ↔ 12 * 10^10 ∣ d := by
  refine ⟨fun h => ?_, clears_multiple⟩
  have he : (-299053604571) * numer 0 + 73360559768 * numer 2 = 1 := by decide
  have hd : 12 * 10^10 ∣ (-299053604571) * (d * numer 0) + 73360559768 * (d * numer 2) :=
    dvd_add (dvd_mul_of_dvd_right (h 0) _) (dvd_mul_of_dvd_right (h 2) _)
  convert hd using 1
  linear_combination -d * he

theorem denominator_scale (d : ℤ) : Clears denom (10^10) d ↔ 10^10 ∣ d := by
  refine ⟨fun h => ?_, clears_multiple⟩
  have he : (-494509351) * denom 0 + 987224219 * 10^10 = 1 := by decide
  have hd : 10^10 ∣ (-494509351) * (d * denom 0) + (987224219 * d) * 10^10 :=
    dvd_add (dvd_mul_of_dvd_right (h 0) _) (dvd_mul_left _ _)
  convert hd using 1
  linear_combination -d * he

end PlanarHgas.Quintic
