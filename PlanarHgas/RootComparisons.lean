import PlanarHgas.IntegerField

/-! Integer radicals and real polynomial roots in the ALGSUM comparisons of Remark 7.7. -/

namespace PlanarHgas

open Polynomial Set

/-- An isolating interval exists for each root of the original polynomial, even
when its multiplicity exceeds one. -/
theorem label_with_polynomial {p : ℤ[X]} (hp : p ≠ 0) {x : ℝ}
    (hx : (p.map (algebraMap ℤ ℝ)).eval x = 0) :
    ∃ l : RootLabel, l.poly = p ∧ l.represents x := by
  let f := p.map (algebraMap ℤ ℝ)
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff
    (FaithfulSMul.algebraMap_injective ℤ ℝ)).mpr hp
  let s := {y | y ∈ f.roots} \ {x}
  have hs : s.Finite := f.roots.finite_toSet.diff
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl x
    (show x ∈ sᶜ from fun h => h.2 rfl)
  obtain ⟨u,hu,hux⟩ := exists_rat_btwn (show x-ε < x by linarith)
  obtain ⟨v,hxv,hv⟩ := exists_rat_btwn (show x < x+ε by linarith)
  have unique (y : ℝ) (hy : y ∈ Icc (u:ℝ) v) (he : f.eval y = 0) : y = x := by
    by_contra hne
    have hmy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1,hy.2]
    exact hb hmy ⟨(mem_roots hf).mpr he, hne⟩
  have huv := hux.trans hxv
  refine ⟨⟨p,u,v⟩,rfl,⟨hux,hxv⟩,?_,?_,hx,fun y hy => unique y (Ioo_subset_Icc_self hy)⟩
  · exact fun e => hux.ne (unique u (left_mem_Icc.mpr huv.le) e)
  · exact fun e => hxv.ne' (unique v (right_mem_Icc.mpr huv.le) e)

/-- The construction works with any Galois group. The isolating intervals
select the individual real roots of the input polynomials. -/
theorem polynomial_sum_labels {n : ℕ} (p : Fin n → ℤ[X]) (hn : ∀ i, p i ≠ 0)
    (x : Fin n → ℝ) (hx : ∀ i, ((p i).map (algebraMap ℤ ℝ)).eval (x i) = 0)
    (b : ℚ) (c : Fin n → ℚ) :
    ∃ l : Fin n → RootLabel, (∀ i, (l i).poly = p i ∧ (l i).represents (x i)) ∧
      (AlgSum.mk n b c l).hasValue (b + ∑ i, (c i : ℝ)*x i) := by
  choose l hl using fun i => label_with_polynomial (hn i) (hx i)
  exact ⟨l,hl,x,fun i => (hl i).2,rfl⟩

/-- Given the sign of the selected real root, integer endpoints suffice.
A zero radicand has one distinct real root at zero, of multiplicity k. -/
noncomputable def kthRootLabel (k : ℕ) (a : ℤ) (negative : Bool) : RootLabel :=
  ⟨X^k - C a,
    if a = 0 then -1 else if negative then -((|a| : ℤ) + 1 : ℚ) else 0,
    if a = 0 then 1 else if negative then 0 else ((|a| : ℤ) + 1 : ℚ)⟩

private theorem kth_abs_bound {k : ℕ} (hk : 0 < k) {a x : ℝ} (hx : x^k = a) :
    |x| < |a|+1 := by
  rcases le_total 1 |x| with h|h
  · have hle := pow_le_pow_right₀ h (show 1 ≤ k from hk)
    rw [pow_one, ← abs_pow, hx] at hle
    linarith
  · rcases h.eq_or_lt with h|h
    · have h' : |a| = 1 := by rw [← hx, abs_pow, h, one_pow]
      linarith
    · linarith [abs_nonneg a]

theorem kthRootLabel_represents {k : ℕ} (hk : 0 < k) {a : ℤ} {x : ℝ}
    (hx : x^k = a) {negative : Bool} (hs : negative = true ↔ x < 0) :
    (kthRootLabel k a negative).represents x := by
  have root (t : ℝ) : (((X^k-C a : ℤ[X]).map (algebraMap ℤ ℝ)).eval t = 0) ↔
      t^k = (a:ℝ) := by simp [sub_eq_zero]
  unfold RootLabel.represents
  dsimp only [kthRootLabel]
  simp only [ne_eq,root]
  by_cases hz : a = 0
  · subst a
    rw [Int.cast_zero] at hx
    have hx0 := eq_zero_of_pow_eq_zero hx
    subst x
    simp [hk.ne']
  have hn : (a:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hx0 : x ≠ 0 := (pow_ne_zero_iff hk.ne').mp (hx.trans_ne hn)
  have habs := abs_lt.mp (kth_abs_bound hk hx)
  have hhi : (|(a:ℝ)|+1)^k ≠ (a:ℝ) := by
    intro he
    have h := kth_abs_bound hk he
    linarith [le_abs_self (|(a:ℝ)|+1)]
  have hlo : (-(|(a:ℝ)|+1))^k ≠ (a:ℝ) := by
    intro he
    have h := kth_abs_bound hk he
    rw [abs_neg] at h
    linarith [le_abs_self (|(a:ℝ)|+1)]
  rcases hx0.lt_or_gt with h|h
  · simp only [if_neg hz, if_pos (hs.mpr h), Rat.cast_neg, Rat.cast_zero, Rat.cast_add,
      Rat.cast_intCast, Rat.cast_one, Rat.cast_abs, Int.cast_abs]
    refine ⟨⟨habs.1,h⟩,hlo,by rw [zero_pow hk.ne']; exact hn.symm,hx,?_⟩
    intro y hy he
    have heq := (pow_left_inj₀ (abs_nonneg y) (abs_nonneg x) hk.ne').mp
      (by rw [← abs_pow, ← abs_pow, he, hx])
    rwa [abs_of_neg hy.2, abs_of_neg h, neg_inj] at heq
  · simp only [if_neg hz, if_neg (mt hs.mp h.not_gt), Rat.cast_zero, Rat.cast_add,
      Rat.cast_intCast, Rat.cast_one, Rat.cast_abs, Int.cast_abs]
    exact ⟨⟨h,habs.2⟩,by rw [zero_pow hk.ne']; exact hn.symm,hhi,hx,
      fun y hy he => (pow_left_inj₀ hy.1.le h.le hk.ne').mp (he.trans hx.symm)⟩

noncomputable def kthRootSum {n : ℕ} (b : ℚ) (c : Fin n → ℚ) (k : Fin n → ℕ)
    (a : Fin n → ℤ) (negative : Fin n → Bool) : AlgSum :=
  ⟨n,b,c,fun i => kthRootLabel (k i) (a i) (negative i)⟩

theorem kthRootSum_spec {n : ℕ} (b : ℚ) (c : Fin n → ℚ) {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) {a : Fin n → ℤ} {x : Fin n → ℝ}
    (hx : ∀ i, (x i)^(k i) = a i) {negative : Fin n → Bool}
    (hs : ∀ i, negative i = true ↔ x i < 0) :
    let s := kthRootSum b c k a negative
    s.hasValue (b + ∑ i, (c i : ℝ) * x i) ∧
    (s.accepts ↔ (b:ℝ) + ∑ i, (c i : ℝ) * x i < 0) ∧
    s.degreeBound = 2 + ∑ i, (2*k i + 4) := by
  intro s
  have hv : s.hasValue (b + ∑ i, (c i : ℝ) * x i) :=
    ⟨x,fun i => kthRootLabel_represents (hk i) (hx i) (hs i),rfl⟩
  refine ⟨hv,AlgSum.accepts_iff hv,?_⟩
  simp only [s,kthRootSum,kthRootLabel,AlgSum.degreeBound,natDegree_X_pow_sub_C]
  rfl

end PlanarHgas
