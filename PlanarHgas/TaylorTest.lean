import PlanarHgas.FactorHeight
import Mathlib.Algebra.Polynomial.Taylor

/-! A root exclusion test for subdivision. After translating the centre
to zero, compare the constant coefficient with each higher term on the
disk. A positive test guarantees a root in a polynomial enlargement. -/
namespace PlanarHgas.Subdivision
open Polynomial

private theorem measure_eq_constant {p : ℂ[X]} (h : ∀ z ∈ p.roots, 1 ≤ ‖z‖) :
    p.mahlerMeasure = ‖p.coeff 0‖ := by
  have he : (p.roots.map (fun a => max 1 ‖a‖)) =
      p.roots.map ((normHom : ℂ →*₀ ℝ).toMonoidHom : ℂ → ℝ) :=
    Multiset.map_congr rfl (fun z hz => max_eq_right (h z hz))
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,he,← MonoidHom.map_multiset_prod,
    (IsAlgClosed.splits p).coeff_zero_eq_leadingCoeff_mul_prod_roots]
  simp

private theorem scale_coeff (p : ℂ[X]) (r : ℂ) (i : ℕ) :
    (p.comp (C r * X)).coeff i = p.coeff i * r^i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp,mul_pow,
      ← C_pow,← mul_assoc,← C_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all

theorem far_coeff {p : ℂ[X]} {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, p.eval z = 0 → r ≤ ‖z‖) (i : ℕ) :
    ‖p.coeff i‖ * r^i ≤ (p.natDegree : ℝ)^i * ‖p.coeff 0‖ := by
  let q := p.comp (C (r:ℂ) * X)
  have he : q.natDegree = p.natDegree := by
    rw [natDegree_comp,natDegree_C_mul (Complex.ofReal_ne_zero.mpr hr.ne'),natDegree_X,mul_one]
  have hm : q.mahlerMeasure = ‖q.coeff 0‖ := by
    apply measure_eq_constant
    intro z hz
    have hz' : q.eval z = 0 := isRoot_of_mem_roots hz
    unfold q at hz'
    rw [eval_comp,eval_mul,eval_C,eval_X] at hz'
    have hh := h _ hz'
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hh
    exact (mul_le_mul_iff_right₀ hr).mp (by simpa using hh)
  have hb := norm_coeff_le_choose_mul_mahlerMeasure i q
  rw [hm,he] at hb
  unfold q at hb
  rw [scale_coeff,scale_coeff,pow_zero,mul_one,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ i)
    (norm_nonneg _))

def Test (p : ℂ[X]) (r : ℝ) : Prop :=
  ∃ i < p.natDegree, ‖p.coeff 0‖ ≤
    (p.natDegree : ℝ) * (‖p.coeff (i+1)‖ * r^(i+1))

theorem root_test {p : ℂ[X]} {w : ℂ} {r : ℝ} (hn : 0 < p.natDegree)
    (hw : p.eval w = 0) (hr : ‖w‖ ≤ r) : Test p r := by
  by_contra! ht
  unfold Test at ht
  push Not at ht
  let f (i : ℕ) := p.coeff (i+1) * w^(i+1)
  have he : ∑ i ∈ Finset.range p.natDegree, f i = -p.coeff 0 := by
    rw [eval_eq_sum_range,Finset.sum_range_succ',pow_zero,mul_one] at hw
    exact eq_neg_of_add_eq_zero_left hw
  have hlt : (p.natDegree : ℝ) * ‖∑ i ∈ Finset.range p.natDegree, f i‖ <
      ∑ _i ∈ Finset.range p.natDegree, ‖p.coeff 0‖ := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)) ?_
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
    intro i hi
    unfold f
    rw [norm_mul,norm_pow]
    refine lt_of_le_of_lt ?_ (ht i (Finset.mem_range.mp hi))
    gcongr
  simp [he] at hlt


theorem test_root {p : ℂ[X]} {r : ℝ} (hr : 0 < r) (ht : Test p r) :
    ∃ z : ℂ, p.eval z = 0 ∧ ‖z‖ < p.natDegree * ((p.natDegree : ℝ)+1) * r := by
  obtain ⟨i,hi,ht⟩ := ht
  let n : ℝ := p.natDegree
  have hn : 0 < n := by unfold n; exact_mod_cast (Nat.zero_le i).trans_lt hi
  by_contra! h
  have hp : 0 < ‖p.coeff 0‖ := by
    rw [norm_pos_iff]
    intro he
    have h0 := h 0 (by rwa [← coeff_zero_eq_eval_zero])
    rw [norm_zero] at h0
    exact (show 0 < n * (n+1) * r by positivity).not_ge h0
  have hb := far_coeff (show 0 < n * (n+1) * r by positivity) h (i+1)
  rw [mul_pow,mul_pow] at hb
  have ht' : ‖p.coeff (i+1)‖ * r^(i+1) * (n+1)^(i+1) ≤ ‖p.coeff 0‖ := by
    apply (mul_le_mul_iff_right₀ (pow_pos hn (i+1))).mp
    convert hb using 1
    ring
  have hlt : n < (n+1)^(i+1) := by
    rw [pow_succ]
    nlinarith [one_le_pow₀ (by linarith : 1 ≤ n+1) (n := i)]
  have hpos := pos_of_mul_pos_right (hp.trans_le ht) hn.le
  exact (mul_lt_mul_of_pos_right hlt hpos).not_ge (by rw [mul_comm ((n+1)^_)]; exact ht'.trans ht)

theorem disk_test {p : ℂ[X]} {c w : ℂ} {r : ℝ} (hn : 0 < p.natDegree)
    (hw : p.eval w = 0) (hr : ‖w-c‖ ≤ r) : Test (taylor c p) r :=
  root_test (by rwa [natDegree_taylor]) (by rwa [taylor_eval_sub]) hr

theorem test_disk {p : ℂ[X]} {c : ℂ} {r : ℝ} (hr : 0 < r) (ht : Test (taylor c p) r) :
    ∃ z : ℂ, p.eval z = 0 ∧ ‖z-c‖ < p.natDegree * ((p.natDegree : ℝ)+1) * r := by
  obtain ⟨z,hz,hb⟩ := test_root hr ht
  rw [taylor_eval] at hz
  rw [natDegree_taylor] at hb
  exact ⟨z+c,hz,by simpa using hb⟩

end PlanarHgas.Subdivision
