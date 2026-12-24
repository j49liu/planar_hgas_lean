import PlanarHgas.SturmSigns

/-! On the real line the sum of all jumps is determined by the two
leading signs. We subtract the cumulative jumps from the right sign and
use connectedness, without choosing an ordering of the roots. -/

namespace PlanarHgas.Sturm
open Polynomial Filter Topology

noncomputable section

def topSign (p : ℝ[X]) := sgn p.leadingCoeff
def botSign (p : ℝ[X]) := sgn (p.leadingCoeff * (-1)^p.natDegree)

theorem top_eventually (p : ℝ[X]) : ∀ᶠ x in atTop, sgn (p.eval x) = topSign p := by
  by_cases h : p.natDegree = 0
  · rw [p.eq_C_of_natDegree_eq_zero h]
    simp [topSign]
  have h₁ := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero h))
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)
  rcases h₁.lt_or_gt with hn|hp
  · filter_upwards [(p.tendsto_atBot_of_leadingCoeff_nonpos hd hn.le).eventually_lt_atBot 0]
      with x hx using (sgn_neg hx).trans (sgn_neg hn).symm
  · filter_upwards [(p.tendsto_atTop_of_leadingCoeff_nonneg hd hp.le).eventually_gt_atTop 0]
      with x hx using (sgn_pos hx).trans (sgn_pos hp).symm

theorem bot_eventually (p : ℝ[X]) : ∀ᶠ x in atBot, sgn (p.eval x) = botSign p := by
  filter_upwards [tendsto_neg_atBot_atTop.eventually (top_eventually (p.comp (-X)))] with x hx
  simpa [topSign,botSign,eval_comp,leadingCoeff_comp (show (-X : ℝ[X]).natDegree ≠ 0 by simp)]
    using hx

variable {p : ℝ[X]} {x : ℝ}

private theorem right_at (h : p.eval x ≠ 0) : rightSign p x = sgn (p.eval x) := by
  obtain ⟨_,ha,hb⟩ := ((near_right p x).and
    ((near_nonroot h).filter_mono nhdsWithin_le_nhds)).exists
  exact ha.symm.trans hb

private def cumulative (p : ℝ[X]) (x : ℝ) : ℤ :=
  ∑ t ∈ p.roots.toFinset, if t ≤ x then jump p t else 0

private theorem root_mem (hp : p ≠ 0) : x ∈ p.roots.toFinset ↔ p.eval x = 0 :=
  Multiset.mem_toFinset.trans (mem_roots hp)

private theorem local_correction (hp : p ≠ 0) :
    IsLocallyConstant fun x => rightSign p x - cumulative p x := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ht : ∀ᶠ y in 𝓝 x, ∀ t ∈ p.roots.toFinset, (t < x → t < y) ∧ (x < t → y < t) := by
    apply (eventually_all_finset _).mpr
    intro t _
    rcases lt_trichotomy t x with h|rfl|h
    · exact (eventually_gt_nhds h).mono fun _ h' => ⟨fun _ => h',fun h'' => (h.asymm h'').elim⟩
    · simp
    · exact (eventually_lt_nhds h).mono fun _ h' => ⟨fun h'' => (h.asymm h'').elim,fun _ => h'⟩
  filter_upwards [ht, eventually_nhdsWithin_iff.mp (near_right p x),
    eventually_nhdsWithin_iff.mp (near_left p x)] with y hy hr hl
  by_cases he : y = x
  · rw [he]
  have hn : p.eval y ≠ 0 := by
    intro h
    have hc := hy y ((root_mem hp).mpr h)
    exact lt_irrefl y ((lt_or_gt_of_ne he).elim hc.1 hc.2)
  rw [right_at hn]
  rcases (lt_or_gt_of_ne he) with h|h
  · have hc : cumulative p x - cumulative p y = jump p x := by
      unfold cumulative
      rw [← Finset.sum_sub_distrib]
      calc
        _ = ∑ t ∈ p.roots.toFinset, if x = t then jump p t else 0 := by
          apply Finset.sum_congr rfl
          intro t hmem
          rcases lt_trichotomy t x with h'|rfl|h'
          · simp [h'.le,(hy t hmem).1 h' |>.le,h'.ne']
          · simp [h.not_ge]
          · simp [h'.not_ge, (hy t hmem).2 h' |>.not_ge,h'.ne]
        _ = _ := by
          rw [Finset.sum_ite_eq]
          split
          · rfl
          · rename_i hx
            exact (jump_zero (mt (root_mem hp).mpr hx)).symm
    rw [hl h]
    unfold jump at hc
    omega
  · have hc : cumulative p y = cumulative p x := by
      apply Finset.sum_congr rfl
      intro t hmem
      by_cases h' : t ≤ x
      · simp [h',h'.trans h.le]
      · simp [h',((hy t hmem).2 (lt_of_not_ge h')).not_ge]
    rw [hr h,hc]

theorem sum_jumps (hp : p ≠ 0) :
    ∑ t ∈ p.roots.toFinset, jump p t = topSign p - botSign p := by
  have ha : ∀ᶠ x in atTop, ∀ t ∈ p.roots.toFinset, t < x :=
    (eventually_all_finset _).mpr fun t _ => eventually_gt_atTop t
  have hb : ∀ᶠ x in atBot, ∀ t ∈ p.roots.toFinset, x < t :=
    (eventually_all_finset _).mpr fun t _ => eventually_lt_atBot t
  obtain ⟨x,hx,ht⟩ := (ha.and (top_eventually p)).exists
  obtain ⟨y,hy,hu⟩ := (hb.and (bot_eventually p)).exists
  have h := (local_correction hp).apply_eq_of_preconnectedSpace x y
  have hn : p.eval x ≠ 0 := fun he => lt_irrefl _ (hx x ((root_mem hp).mpr he))
  have hm : p.eval y ≠ 0 := fun he => lt_irrefl _ (hy y ((root_mem hp).mpr he))
  have h₁ : cumulative p x = ∑ t ∈ p.roots.toFinset, jump p t :=
    Finset.sum_congr rfl fun t hm => if_pos (hx t hm).le
  have h₂ : cumulative p y = 0 := Finset.sum_eq_zero fun t hm => if_neg (hy t hm).not_ge
  rw [h₁,h₂,right_at hn,right_at hm,ht,hu] at h
  omega

end
end PlanarHgas.Sturm
