import PlanarHgas.AlgSum
import PlanarHgas.QuotientApprox
import PlanarHgas.SignQuery

/-! Linking the residue identity to the Newton approximations and the
integer comparison, including a zero residue sum. -/
namespace PlanarHgas.Newton
open Polynomial Complex

private theorem eval_int (P : ℤ[X]) (t : ℝ) :
    (P.map (algebraMap ℤ ℂ)).eval (t : ℂ) =
      Complex.ofReal ((P.map (algebraMap ℤ ℝ)).eval t) := by
  change _ = Complex.ofRealHom _
  rw [← eval_map_apply, Polynomial.map_map,
    RingHom.ext_int (Complex.ofRealHom.comp (algebraMap ℤ ℝ)) (algebraMap ℤ ℂ)]
  rfl

/-- In the square-free case the residues are A(z)/D'(z), the same
weights that occur in the quotient-algebra iteration. -/
theorem simple_poles_data {q : IntegralInput} (hv : q.valid)
    (hs : (q.D.map (algebraMap ℤ ℂ)).Separable) :
    let S := upperSum (poles q.D) (residue q.A q.D)
    (∑ z ∈ poles q.D, residue q.A q.D z = 0) ∧ S.re = 0 ∧ q.value = -2 * Real.pi * S.im := by
  let A := q.A.map (algebraMap ℤ ℂ)
  let D := q.D.map (algebraMap ℤ ℂ)
  have hd : D ≠ 0 := hs.ne_zero
  have he (t : ℝ) : D.eval (t : ℂ) ≠ 0 := by
    rw [show D = q.D.map (algebraMap ℤ ℂ) from rfl, eval_int]
    exact ofReal_ne_zero.mpr (hv.2 t)
  have hnr (z : ℂ) (hz : z ∈ poles q.D) : z.im ≠ 0 := by
    intro h
    apply he z.re
    rw [show (z.re : ℂ) = z from Complex.ext rfl h.symm]
    exact isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)
  have hdeg : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree := by
    rcases hv.1 with h|h
    · exact Or.inl (by simp [A,h])
    · exact Or.inr (by simpa only [A,D,natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]
        using h)
  have hlt : A.degree < D.degree := by
    rcases hdeg with h|h
    · rw [h, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hd)
    · exact degree_lt_degree (by omega)
  have hsum : ∑ z ∈ poles q.D, residue q.A q.D z = 0 := by
    change ∑ z ∈ D.roots.toFinset, A.eval z / D.derivative.eval z = 0
    rw [← ell_eq_sum (D := D) hs A, ell, (mod_eq_self_iff hd).mpr hlt]
    rcases hdeg with h|h
    · simp [h]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
  refine ⟨hsum, ?_⟩
  have hint := (intsign_field (IntegralInput.gap hv) hv.2).2.1
  refine (integral_of_fractions (poles q.D) id (fun _ => 1) (fun z _ => residue q.A q.D z)
    hnr (fun _ _ => Nat.one_pos) hsum hint ?_).2
  intro t
  have h := simple_fractions (IsAlgClosed.splits D) hs A (he t)
  rw [(Polynomial.div_eq_zero_iff hd).mpr hlt, eval_zero, zero_add] at h
  unfold A D at h
  rw [eval_int,eval_int] at h
  simpa only [Finset.sum_range_one, id_eq, zero_add, pow_one, ofReal_div, IntegralInput.den,
    IntegralInput.num, poles, residue] using h

theorem simple_poles_integral {q : IntegralInput} (hv : q.valid)
    (hs : (q.D.map (algebraMap ℤ ℂ)).Separable) :
    let S := upperSum (poles q.D) (residue q.A q.D)
    S.re = 0 ∧ q.value = -2 * Real.pi * S.im := by
  exact (simple_poles_data hv hs).2

end PlanarHgas.Newton
