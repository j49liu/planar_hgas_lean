import PlanarHgas.AlgSum

/-! Integer coefficient lists for the inverse tangent-chart construction. -/
namespace PlanarHgas
open Polynomial

def IntegerForm (d : ℕ) (P : Component) : Prop :=
  ∃ a : Fin (d+1) → ℤ, P = dense d (fun i => (a i : ℝ))

namespace IntegerForm
variable {P Q : Component} {d : ℕ}

theorem add (hp : IntegerForm d P) (hq : IntegerForm d Q) :
    IntegerForm d (fun x y => P x y + Q x y) := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  refine ⟨fun i => a i + b i, ?_⟩
  funext x y
  simp only [dense, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem sub (hp : IntegerForm d P) (hq : IntegerForm d Q) :
    IntegerForm d (fun x y => P x y - Q x y) := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  refine ⟨fun i => a i - b i, ?_⟩
  funext x y
  simp only [dense, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem mulX (hp : IntegerForm d P) : IntegerForm (d+1) (fun x y => x * P x y) := by
  obtain ⟨a,rfl⟩ := hp
  refine ⟨Fin.snoc a 0, ?_⟩
  funext x y
  simp only [dense]
  rw [Fin.sum_univ_castSucc (n := d+1), Fin.snoc_last, Int.cast_zero, zero_mul, zero_mul,
    add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.snoc_castSucc, Fin.val_castSucc, show d + 1 - i.val = d - i.val + 1 by omega, pow_succ]
  ring

theorem mulY (hp : IntegerForm d P) : IntegerForm (d+1) (fun x y => y * P x y) := by
  obtain ⟨a,rfl⟩ := hp
  refine ⟨Fin.cons 0 a, ?_⟩
  funext x y
  simp only [dense]
  rw [Fin.sum_univ_succ (n := d+1), Fin.cons_zero, Int.cast_zero, zero_mul, zero_mul,
    zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.cons_succ, Fin.val_succ, Nat.add_sub_add_right, pow_succ y]
  ring

theorem from_poly (d : ℕ) (A : ℤ[X]) :
    IntegerForm d (homogenize d (A.map (algebraMap ℤ ℝ))) := by
  refine ⟨fun i => A.coeff i.val, ?_⟩
  simp [homogenize, coeff_map]

end IntegerForm

noncomputable def IntegralInput.first (q : IntegralInput) : Component :=
  spinX (numeratorForm q.num q.den) (homogenize q.den.natDegree q.den)

noncomputable def IntegralInput.second (q : IntegralInput) : Component :=
  spinY (numeratorForm q.num q.den) (homogenize q.den.natDegree q.den)

theorem IntegralInput.integer_forms (q : IntegralInput) :
    IntegerForm (q.D.natDegree + 1) q.first ∧ IntegerForm (q.D.natDegree + 1) q.second := by
  have hdeg : q.den.natDegree = q.D.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ) _
  have hv : IntegerForm q.den.natDegree (homogenize q.den.natDegree q.den) :=
    IntegerForm.from_poly _ q.D
  have hu : IntegerForm q.den.natDegree (numeratorForm q.num q.den) := by
    let σ : ℤ := if 0 < q.den.eval 0 then 1 else -1
    have hσ : (σ : ℝ) = (if 0 < q.den.eval 0 then 1 else -1) := by unfold σ; split <;> simp
    have h := IntegerForm.from_poly q.den.natDegree (C (-σ) * ((1 + X^2) * q.A))
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, map_neg] at h
    change IntegerForm _ (homogenize _ (C (-(σ : ℝ)) * ((1 + X ^ 2) * q.num))) at h
    rw [hσ] at h
    exact h
  rw [← hdeg]
  exact ⟨hu.mulX.sub hv.mulY, hu.mulY.add hv.mulX⟩

/-- The integral construction, now with the bit model's integer input and
integer output coefficient lists. The value of J includes its sign. -/
theorem integral_to_field {q : IntegralInput} (hq : q.valid) :
    let d := q.D.natDegree + 1
    ∃ a b : Fin (d+1) → ℤ,
      let P := dense d (fun i => (a i : ℝ))
      let Q := dense d (fun i => (b i : ℝ))
      let F := field P Q
      P = q.first ∧ Q = q.second ∧ (∀ θ, angular P Q θ ≠ 0) ∧
      turnIntegral P Q = -2 * q.value ∧
      (GAS F ↔ q.accepts) ∧ (Lyapunov F ↔ 0 ≤ q.value) ∧ (Centre F ↔ q.value = 0) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := q.integer_forms
  obtain ⟨hrot,_,hi,_⟩ := intsign_field (IntegralInput.gap hq) hq.2
  obtain ⟨hg,hl,hc⟩ := intsign_tests (IntegralInput.gap hq) hq.2
  refine ⟨a,b,ha.symm,hb.symm,?_⟩
  dsimp only
  rw [← ha, ← hb, IntegralInput.accepts, and_iff_right hq]
  exact ⟨hrot,hi,hg,hl,hc⟩

/-- One field handles the strict sign, weak sign and equality tests
for a rational linear combination of isolated real algebraic roots. -/
theorem algsum_to_bounded_field {s : AlgSum} {x : ℝ} (hs : s.hasValue x) :
    ∃ (d : ℕ) (_ : Odd d) (_ : d ≤ s.degreeBound + 1) (a b : Fin (d+1) → ℤ),
      let P := dense d (fun i => (a i : ℝ))
      let Q := dense d (fun i => (b i : ℝ))
      let F := field P Q
      (∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q = 2 * Real.pi * x ∧
        (GAS F ↔ s.accepts) ∧ (Lyapunov F ↔ x ≤ 0) ∧ (Centre F ↔ x = 0) := by
  obtain ⟨q,hle,hq,_,he,hsgn⟩ := algsum_to_bounded_integral hs
  obtain ⟨a,b,_,_,hr,hi,hg,hl,hc⟩ := integral_to_field hq
  have hd : Odd (q.D.natDegree + 1) := by
    have h := even_natDegree_of_no_real_roots hq.2
    rw [IntegralInput.den, natDegree_map_eq_of_injective
      (FaithfulSMul.algebraMap_injective ℤ ℝ)] at h
    obtain ⟨k,hk⟩ := h
    exact ⟨k,by omega⟩
  refine ⟨_, hd, Nat.add_le_add_right hle 1, a, b, hr, hi.trans (by rw [he]; ring), hg.trans hsgn, hl.trans ?_, hc.trans ?_⟩
  · rw [he, neg_mul, neg_nonneg]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h Real.pi_pos,
      mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le⟩
  · rw [he, mul_eq_zero, or_iff_right (neg_ne_zero.mpr Real.pi_pos.ne')]

theorem algsum_to_field {s : AlgSum} {x : ℝ} (hs : s.hasValue x) :
    ∃ (d : ℕ) (_ : Odd d) (a b : Fin (d+1) → ℤ),
      let P := dense d (fun i => (a i : ℝ))
      let Q := dense d (fun i => (b i : ℝ))
      let F := field P Q
      (∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q = 2 * Real.pi * x ∧
        (GAS F ↔ s.accepts) ∧ (Lyapunov F ↔ x ≤ 0) ∧ (Centre F ↔ x = 0) := by
  obtain ⟨d,hd,_,a,b,h⟩ := algsum_to_bounded_field hs
  exact ⟨d,hd,a,b,h⟩

end PlanarHgas
