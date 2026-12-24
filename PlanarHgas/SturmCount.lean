import PlanarHgas.SturmTarski

/-! Convert doubled sign queries to counts of distinct real roots. -/
namespace PlanarHgas.Sturm
open Polynomial

noncomputable section

def twice (f w : ℝ[X]) := loop ((f.derivative*w).natDegree+1) f (f.derivative*w)

theorem twice_one {f : ℝ[X]} (hf : f ≠ 0) :
    twice f 1 = 2 * (f.roots.toFinset.card : ℤ) := by
  rw [twice,tarski hf]
  simp [sgn_pos (by norm_num : (0:ℝ)<1)]

theorem positive_count {f : ℝ[X]} (hf : f ≠ 0) (w : ℝ[X]) :
    twice f w + twice f (w*w) =
      4 * ((f.roots.toFinset.filter (fun x => 0 < w.eval x)).card : ℤ) := by
  rw [twice,twice,tarski hf,tarski hf,← mul_add,← Finset.sum_add_distrib,Finset.mul_sum]
  calc
    _ = ∑ x ∈ f.roots.toFinset, if 0 < w.eval x then (4:ℤ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [eval_mul,sgn_mul]
      rcases lt_trichotomy (w.eval x) 0 with h|h|h
      · rw [sgn_neg h,if_neg h.not_gt]; norm_num
      · simp [h]
      · rw [sgn_pos h,if_pos h]; norm_num
    _ = _ := by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem negative_criterion {f : ℝ[X]} (hf : f ≠ 0) (w : ℝ[X]) :
    twice f (-w) + twice f (-w * -w) = 2 * twice f 1 ↔
      ∀ x : ℝ, f.eval x = 0 → w.eval x < 0 := by
  rw [positive_count hf,twice_one hf]
  have h : (f.roots.toFinset.filter (fun x => 0 < (-w).eval x)).card =
      f.roots.toFinset.card ↔ ∀ x : ℝ, f.eval x = 0 → w.eval x < 0 := by
    rw [Finset.card_filter_eq_iff]
    simp only [Multiset.mem_toFinset,mem_roots hf,IsRoot.def,eval_neg,neg_pos]
  rw [← h]
  omega

theorem no_roots_criterion {f : ℝ[X]} (hf : f ≠ 0) :
    twice f 1 = 0 ↔ ∀ x : ℝ, f.eval x ≠ 0 := by
  rw [twice_one hf]
  simp only [mul_eq_zero, Int.ofNat_eq_zero, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem,Multiset.mem_toFinset,mem_roots hf,IsRoot.def]
  simp

theorem negative_everywhere (w : ℝ[X]) :
    (w.eval 0 < 0 ∧ ∀ x : ℝ, w.eval x ≠ 0) ↔ ∀ x, w.eval x < 0 := by
  refine ⟨fun ⟨h₀,h⟩ x => ?_, fun h => ⟨h 0, fun x => (h x).ne⟩⟩
  by_contra! hn
  obtain ⟨t,ht⟩ := intermediate_value_univ 0 x w.continuous
    (show 0 ∈ Set.Icc _ _ from ⟨h₀.le,hn⟩)
  exact h t ht

end
end PlanarHgas.Sturm
