import PlanarHgas.SturmAlgorithm

/-! Distinct real roots in open rational intervals. Endpoints that are
roots contribute zero. The separate label check rejects such endpoints. -/

namespace PlanarHgas.Sturm
open Polynomial DenseRat Set

def intervalCount (a : List ℚ) (l r : ℚ) : ℤ :=
  positive a [-(l*r),l+r,-1] / 4

theorem intervalCount_spec {a : List ℚ} (ha : poly a ≠ 0) {l r : ℚ} (hlr : l < r) :
    intervalCount a l r =
      (((poly a).roots.toFinset.filter (fun t => t ∈ Ioo (l : ℝ) r)).card : ℤ) := by
  have hv (t : ℝ) : (0 < (poly [-(l*r),l+r,-1]).eval t) ↔ t ∈ Ioo (l : ℝ) r := by
    have ht : (poly [-(l*r),l+r,-1]).eval t = (t-l)*(r-t) := by
      simp [poly_cons]
      ring
    have h : (l : ℝ) < r := by exact_mod_cast hlr
    rw [ht,mul_pos_iff]
    simp only [sub_pos, sub_neg,mem_Ioo]
    exact or_iff_left (fun he => (he.1.trans h).not_gt he.2)
  rw [intervalCount,positive_spec ha]
  simp_rw [hv]
  omega

private theorem root_filter {a : List ℚ} (ha : poly a ≠ 0) (l r : ℚ) (x : ℝ) :
    x ∈ (poly a).roots.toFinset.filter (fun t => t ∈ Ioo (l : ℝ) r) ↔
      x ∈ Ioo (l : ℝ) r ∧ (poly a).eval x = 0 := by
  rw [Finset.mem_filter,Multiset.mem_toFinset,mem_roots ha,IsRoot.def,and_comm]

theorem intervalCount_pos {a : List ℚ} (ha : poly a ≠ 0) {l r : ℚ} (hlr : l < r) :
    0 < intervalCount a l r ↔ ∃ x ∈ Ioo (l : ℝ) r, (poly a).eval x = 0 := by
  rw [intervalCount_spec ha hlr,Int.natCast_pos,Finset.card_pos]
  exact exists_congr (root_filter ha l r)

theorem intervalCount_one {a : List ℚ} (ha : poly a ≠ 0) {l r : ℚ} (hlr : l < r) :
    intervalCount a l r = 1 ↔ ∃! x : ℝ, x ∈ Ioo (l : ℝ) r ∧ (poly a).eval x = 0 := by
  rw [intervalCount_spec ha hlr,Nat.cast_eq_one,Finset.card_eq_one]
  constructor
  · rintro ⟨x,hx⟩
    simp_rw [← root_filter ha,hx,Finset.mem_singleton]
    exact ⟨x,rfl,fun _ h => h⟩
  · rintro ⟨x,hx,huniq⟩
    refine ⟨x, ?_⟩
    ext t
    rw [root_filter ha,Finset.mem_singleton]
    exact ⟨huniq t, by rintro rfl; exact hx⟩

end PlanarHgas.Sturm
