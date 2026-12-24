import PlanarHgas.Labels
import PlanarHgas.AlgebraicIntegral
import PlanarHgas.Arithmetic

/-! Exact values and signs underlying the ALGSUM and INTSIGN reductions.
The witnesses here do not have running-time bounds. -/
namespace PlanarHgas
open Polynomial

structure AlgSum where
  count : ℕ
  offset : ℚ
  weights : Fin count → ℚ
  labels : Fin count → RootLabel

def AlgSum.hasValue (a : AlgSum) (x : ℝ) : Prop :=
  ∃ y : Fin a.count → ℝ, (∀ i, (a.labels i).represents (y i)) ∧
    x = (a.offset : ℝ) + ∑ i, (a.weights i : ℝ) * y i

def AlgSum.accepts (a : AlgSum) : Prop := ∃ x < (0 : ℝ), a.hasValue x

theorem AlgSum.unique {a : AlgSum} {x y : ℝ} (hx : a.hasValue x) (hy : a.hasValue y) :
    x = y := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  rw [show f = g from funext fun i => RootLabel.unique (hf i) (hg i)]

theorem AlgSum.accepts_iff {a : AlgSum} {x : ℝ} (hx : a.hasValue x) : a.accepts ↔ x < 0 := by
  refine ⟨?_, fun h => ⟨x,h,hx⟩⟩
  rintro ⟨y,hy,he⟩
  exact (AlgSum.unique hx he).trans_lt hy

structure IntegralInput where
  A : ℤ[X]
  D : ℤ[X]

noncomputable def IntegralInput.num (q : IntegralInput) := q.A.map (algebraMap ℤ ℝ)
noncomputable def IntegralInput.den (q : IntegralInput) := q.D.map (algebraMap ℤ ℝ)

def IntegralInput.valid (q : IntegralInput) : Prop :=
  (q.A = 0 ∨ q.A.natDegree + 2 ≤ q.D.natDegree) ∧ ∀ t : ℝ, q.den.eval t ≠ 0

noncomputable def IntegralInput.value (q : IntegralInput) :=
  ∫ t : ℝ, q.num.eval t / q.den.eval t

def IntegralInput.accepts (q : IntegralInput) : Prop := q.valid ∧ 0 < q.value

theorem IntegralInput.gap {q : IntegralInput} (h : q.valid) :
    q.num = 0 ∨ q.num.natDegree + 2 ≤ q.den.natDegree := by
  rcases h.1 with hz | hd
  · exact Or.inl (by simp [num,hz])
  · exact Or.inr (by simpa only [num,den,natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ)] using hd)

theorem RootLabel.realizedWithin {l : RootLabel} {x : ℝ} (hx : l.represents x) :
    RealizedWithin x (2 * l.poly.natDegree + 4) := by
  let p := l.poly.map (algebraMap ℤ ℚ)
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff
    (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr (fun e => hx.2.1 (by simp [e]))
  have he : aeval x p = 0 := by
    rw [← eval_map_algebraMap]
    unfold p
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact hx.2.2.2.1
  have hd := natDegree_le_of_dvd (minpoly.dvd ℚ x he) hp
  unfold p at hd
  rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)] at hd
  obtain ⟨A,D,hle,h⟩ := algebraic_realized_within (RootLabel.algebraic hx)
  exact ⟨A,D,by omega,h⟩

def AlgSum.degreeBound (a : AlgSum) :=
  2 + ∑ i, (2 * (a.labels i).poly.natDegree + 4)

theorem AlgSum.realizedWithin {a : AlgSum} {x : ℝ} (hx : a.hasValue x) :
    RealizedWithin x a.degreeBound := by
  classical
  obtain ⟨f,hf,rfl⟩ := hx
  unfold degreeBound
  suffices h : ∀ s : Finset (Fin a.count),
      RealizedWithin ((a.offset : ℝ) + ∑ i ∈ s, (a.weights i : ℝ) * f i)
        (2 + ∑ i ∈ s, (2 * (a.labels i).poly.natDegree + 4)) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using realized_rat_within a.offset
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_left_comm, add_left_comm (2 : ℕ)]
    exact ((RootLabel.realizedWithin (hf i)).rat_mul (a.weights i)).add ih

/-- Clear denominators with the same positive scale on both polynomials.
The strict sign and the equality case survive even for an empty sum. -/
theorem algsum_to_bounded_integral {a : AlgSum} {x : ℝ} (hx : a.hasValue x) :
    ∃ q : IntegralInput, q.D.natDegree ≤ a.degreeBound ∧ q.valid ∧ (∀ t : ℝ, 0 < q.den.eval t) ∧
      q.value = -Real.pi * x ∧ (q.accepts ↔ a.accepts) := by
  have hr := AlgSum.realizedWithin hx
  obtain ⟨A,D,hle,hdeg,hd,he⟩ := (hr.rat_mul (-1)).integer
  let q : IntegralInput := ⟨A,D⟩
  have hv : q.valid := ⟨Or.inr hdeg, fun t => (hd t).ne'⟩
  have eq : q.value = -Real.pi * x := by
    simpa only [Rat.cast_neg, Rat.cast_one, neg_one_mul, one_mul, mul_neg, neg_mul] using he
  refine ⟨q,hle,hv,hd,eq,?_⟩
  rw [IntegralInput.accepts, and_iff_right hv, eq, neg_mul, neg_pos, AlgSum.accepts_iff hx]
  exact ⟨fun h => neg_of_mul_neg_right h Real.pi_pos.le, mul_neg_of_pos_of_neg Real.pi_pos⟩

theorem algsum_to_integral {a : AlgSum} {x : ℝ} (hx : a.hasValue x) :
    ∃ q : IntegralInput, q.valid ∧ (∀ t : ℝ, 0 < q.den.eval t) ∧
      q.value = -Real.pi * x ∧ (q.accepts ↔ a.accepts) := by
  obtain ⟨q,_,h⟩ := algsum_to_bounded_integral hx
  exact ⟨q,h⟩

/-- The reverse construction gives weight one to each imaginary part of
an upper-half-plane residue, keeping repetitions as separate summands. -/
theorem integral_to_algsum {q : IntegralInput} (hv : q.valid) :
    ∃ (a : AlgSum) (x : ℝ), a.offset = 0 ∧ (∀ i, a.weights i = 1) ∧ a.hasValue x ∧
      q.value = -2 * Real.pi * x ∧ (a.accepts ↔ q.accepts) := by
  classical
  let A := q.A.map (algebraMap ℤ ℚ)
  let D := q.D.map (algebraMap ℤ ℚ)
  have gap : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree := by
    rcases hv.1 with hz | hd
    · exact Or.inl (by simp [A,hz])
    · exact Or.inr (by simpa only [A,D,natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)] using hd)
  have en : A.map (algebraMap ℚ ℝ) = q.num := by
    rw [IntegralInput.num, IsScalarTower.algebraMap_eq ℤ ℚ ℝ, ← Polynomial.map_map]
  have ed : D.map (algebraMap ℚ ℝ) = q.den := by
    rw [IntegralInput.den, IsScalarTower.algebraMap_eq ℤ ℚ ℝ, ← Polynomial.map_map]
  have hn : ∀ t : ℝ, (D.map (algebraMap ℚ ℝ)).eval t ≠ 0 := ed.symm ▸ hv.2
  obtain ⟨s,β,hβ,eq,sgn⟩ := integral_algebraic_sum gap hn
  rw [en,ed] at eq sgn
  let e := (Fintype.equivFin ↥s).symm
  let f (i : Fin (Fintype.card ↥s)) := β (e i)
  have hex (i) := exists_label (hβ _ (e i).property)
  choose labels hl using hex
  let a : AlgSum := ⟨_,0,fun _ => 1,labels⟩
  have ha : a.hasValue (∑ z ∈ s, β z) := by
    refine ⟨f,hl,?_⟩
    simp only [a, Rat.cast_zero, Rat.cast_one, zero_add, one_mul]
    exact ((e.sum_comp (fun z => β z.val)).trans (Finset.sum_coe_sort s β)).symm
  refine ⟨a,_,rfl,fun _ => rfl,ha,eq,?_⟩
  rw [AlgSum.accepts_iff ha, IntegralInput.accepts, and_iff_right hv]
  exact sgn.symm

end PlanarHgas
