import PlanarHgas.ResidueLabels
import PlanarHgas.PolePrecisionBounds

/-! Number of summands and a common defining polynomial for the reverse
map from rational integrals to sums of real algebraic numbers. -/
namespace PlanarHgas
open Polynomial Newton

theorem integral_to_bounded_algsum {q : IntegralInput} (hv : q.valid) :
    ∃ (a : AlgSum) (x : ℝ) (B : ℤ[X]), 2 * a.count ≤ q.D.natDegree ∧
      (B.map (algebraMap ℤ ℂ)).Separable ∧ B.natDegree ≤ q.D.natDegree ^ 2 ∧
      (∀ i, (a.labels i).poly = B) ∧ a.offset = 0 ∧ (∀ i, a.weights i = 1) ∧
      a.hasValue x ∧ q.value = -2 * Real.pi * x ∧ (a.accepts ↔ q.accepts) := by
  classical
  obtain ⟨p,hp,he,hs,_,hle⟩ := IntegralInput.hermite hv
  obtain ⟨B,hb,hdeg,hroot⟩ := imaginary_polynomial p.A hs
  let s := (poles p.D).filter (fun z => 0 < z.im)
  let β := fun z => (residue p.A p.D z).im
  let e := (Fintype.equivFin ↥s).symm
  let f (i : Fin (Fintype.card ↥s)) := β (e i)
  have hex (i) : ∃ l : RootLabel, l.poly = B ∧ l.represents (f i) :=
    PolePrecision.label_of_root hb (hroot _ (Finset.mem_filter.mp (e i).property).1)
  choose labels hpoly hl using hex
  let a : AlgSum := ⟨_,0,fun _ => 1,labels⟩
  have ha : a.hasValue (∑ z ∈ s, β z) := by
    refine ⟨f,hl,?_⟩
    simp only [a, Rat.cast_zero, Rat.cast_one, zero_add, one_mul]
    exact ((e.sum_comp (fun z => β z.val)).trans (Finset.sum_coe_sort s β)).symm
  have hnum : 2 * a.count ≤ q.D.natDegree := by
    have hd : p.D ≠ 0 := fun h => hp.2 0 (by simp [IntegralInput.den,h])
    change 2 * Fintype.card ↥s ≤ _
    rw [Fintype.card_coe, ← half_poles hd hp.2, poles_card hs]
    exact hle
  have hj : q.value = -2 * Real.pi * ∑ z ∈ s, β z := by
    rw [← he, (simple_poles_integral hp hs).2, upperSum, Complex.im_sum]
  refine ⟨a,_,B,hnum,hb,hdeg.trans (Nat.pow_le_pow_left hle 2),hpoly,rfl,fun _ => rfl,ha,hj,?_⟩
  rw [AlgSum.accepts_iff ha, IntegralInput.accepts, and_iff_right hv, hj, neg_mul, neg_mul, neg_pos]
  have hπ := mul_pos zero_lt_two Real.pi_pos
  exact ⟨mul_neg_of_pos_of_neg hπ, fun h => neg_of_mul_neg_right h hπ.le⟩

end PlanarHgas
