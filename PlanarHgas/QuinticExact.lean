import PlanarHgas.QuinticField
import PlanarHgas.QuinticScales
import PlanarHgas.QuinticGal
import PlanarHgas.DenseInt
import Mathlib.Data.Nat.Size

/-! Exact degrees, bit counts, and the obstruction to radicals for the
normalized rotation integral of the explicit quintic example. -/

namespace PlanarHgas.Quintic
open DenseRat Polynomial

private theorem degree_list {n : ℕ} (g : Fin (n+1) → ℤ) (h : g (Fin.last n) ≠ 0) :
    (intPoly (List.ofFn g)).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_intPoly, List.getElem?_eq_none (by simp; omega)]
    rfl
  · rw [coeff_intPoly, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
    exact h

theorem degrees :
    (intPoly (List.ofFn numer)).natDegree = 14 ∧
    (intPoly (List.ofFn denom)).natDegree = 16 ∧
    (intPoly (List.ofFn a)).natDegree = 17 ∧
    (intPoly (List.ofFn b)).natDegree = 17 :=
  ⟨degree_list numer (by decide), degree_list denom (by decide),
   degree_list a (by decide), degree_list b (by decide)⟩

theorem coefficient_width :
    (∀ i, (a i).natAbs.size ≤ 41 ∧ (b i).natAbs.size ≤ 41) ∧
    (a 10).natAbs.size = 41 ∧ (b 11).natAbs.size = 41 := by
  have hs : Nat.size 2145195028000 = 41 := by decide
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨ha,hb⟩ := coefficient_bound i
    rw [← hs]
    rw [← Int.natCast_natAbs] at ha hb
    exact ⟨Nat.size_le_size (by exact_mod_cast ha), Nat.size_le_size (by exact_mod_cast hb)⟩
  · exact ⟨hs,hs⟩

theorem normalized_turn_not_by_radicals :
    (↑(turnIntegral P Q / Real.pi) : ℂ) ∉ solvableByRad ℚ ℂ := by
  obtain ⟨α,h,_,_⟩ := quintic_label
  have he : (↑(turnIntegral P Q / Real.pi) : ℂ) = 24 * ((α:ℂ) + 7/6) := by
    rw [exact_turn h, mul_right_comm, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    push_cast
    rfl
  rw [he]
  intro hr
  apply not_by_radicals h
  have ha : (α : ℂ) = 24 * ((α:ℂ) + 7/6) / 24 - 7/6 := by ring
  rw [ha]
  exact sub_mem (div_mem hr (ofNat_mem _ _)) (div_mem (ofNat_mem _ _) (ofNat_mem _ _))

end PlanarHgas.Quintic
