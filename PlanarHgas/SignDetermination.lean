import PlanarHgas.SturmCount

/-!
# Sign determination from bounded products

Filtering by one prescribed sign costs two factors. The empty product
then counts the points remaining after every coordinate has been fixed.
The argument works on any finite sets, including the empty root set.
-/

namespace PlanarHgas.Sturm
open Polynomial Finset

variable {ι : Type*}

/-- A doubled sign indicator is quadratic in the sign. -/
private theorem selector (s : ℤ) :
    ∃ a b c : ℤ, ∀ (t : ℝ) (w : ℤ),
      2 * (if sgn t = s then w else 0) =
        a*w + b*(sgn t*w) + c*(sgn t*(sgn t*w)) := by
  by_cases hz : s = 0
  · refine ⟨2,0,-2,fun t w => ?_⟩
    rcases lt_trichotomy t 0 with h|h|h
    · rw [sgn_neg h,hz]; norm_num
    · simp [h,hz]
    · rw [sgn_pos h,hz]; norm_num
  by_cases hp : s = 1
  · refine ⟨0,1,1,fun t w => ?_⟩
    rcases lt_trichotomy t 0 with h|h|h
    · rw [sgn_neg h,hp]; norm_num
    · simp [h,hp]
    · rw [sgn_pos h,hp]; simp; ring
  by_cases hn : s = -1
  · refine ⟨0,-1,1,fun t w => ?_⟩
    rcases lt_trichotomy t 0 with h|h|h
    · rw [sgn_neg h,hn]; simp; ring
    · simp [h,hn]
    · rw [sgn_pos h,hn]; norm_num
  refine ⟨0,0,0,fun t w => ?_⟩
  rcases lt_trichotomy t 0 with h|h|h
  · simp [sgn_neg h,Ne.symm hn]
  · simp [h,Ne.symm hz]
  · simp [sgn_pos h,Ne.symm hp]

private noncomputable def signSum (S : Finset ℝ) (p : ι → ℝ[X]) (l : List ι) :=
  ∑ x ∈ S, sgn ((l.map p).prod.eval x)

private theorem filter_formula (i : ι) (s : ℤ) :
    ∃ a b c : ℤ, ∀ (S : Finset ℝ) (p : ι → ℝ[X]) (l : List ι),
      2 * signSum (S.filter fun x => sgn ((p i).eval x) = s) p l =
        a * signSum S p l + b * signSum S p (i::l) + c * signSum S p (i::i::l) := by
  obtain ⟨a,b,c,h⟩ := selector s
  refine ⟨a,b,c,fun S p l => ?_⟩
  simp only [signSum,sum_filter,mul_sum,← sum_add_distrib,List.map_cons,List.prod_cons,
    eval_mul,sgn_mul]
  exact sum_congr rfl fun x _ => h _ _

private theorem filter_count (p q : ι → ℝ[X]) (s : ι → ℤ) (u : Finset ι)
    (S T : Finset ℝ) (h : ∀ l : List ι, l.length ≤ 2*u.card → signSum S p l = signSum T q l) :
    (S.filter fun x => ∀ i ∈ u, sgn ((p i).eval x) = s i).card =
    (T.filter fun x => ∀ i ∈ u, sgn ((q i).eval x) = s i).card := by
  classical
  induction u using Finset.induction_on generalizing S T with
  | empty =>
    have h₀ := h [] (by simp)
    simpa [signSum,sgn_pos (by norm_num : (0 : ℝ) < 1)] using h₀
  | @insert i u hi ih =>
    rw [card_insert_of_notMem hi] at h
    let A := S.filter fun x => sgn ((p i).eval x) = s i
    let B := T.filter fun x => sgn ((q i).eval x) = s i
    have h₁ : ∀ l : List ι, l.length ≤ 2*u.card → signSum A p l = signSum B q l := by
      intro l hl
      obtain ⟨a,b,c,he⟩ := filter_formula i (s i)
      apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
      unfold A B
      rw [he,he,h l (by omega),h (i::l) (by simp only [List.length_cons]; omega),
        h (i::i::l) (by simp only [List.length_cons]; omega)]
    simpa only [A,B,filter_filter,forall_mem_insert] using ih A B h₁

variable [Fintype ι] {f g : ℝ[X]} {p q : ι → ℝ[X]}

/-- Equality of the bounded queries determines the number of distinct
real roots with any prescribed signs. -/
theorem sign_counts (h : ∀ l : List ι, l.length ≤ 2 * Fintype.card ι →
    (∑ x ∈ f.roots.toFinset, sgn ((l.map p).prod.eval x)) =
      ∑ x ∈ g.roots.toFinset, sgn ((l.map q).prod.eval x)) (s : ι → ℤ) :
    (f.roots.toFinset.filter fun x => ∀ i, sgn ((p i).eval x) = s i).card =
    (g.roots.toFinset.filter fun x => ∀ i, sgn ((q i).eval x) = s i).card := by
  have ht := filter_count p q s univ f.roots.toFinset g.roots.toFinset
    (fun l hl => h l (by rwa [card_univ] at hl))
  simpa only [mem_univ,forall_const] using ht

theorem sign_determination (h : ∀ l : List ι, l.length ≤ 2 * Fintype.card ι →
    (∑ x ∈ f.roots.toFinset, sgn ((l.map p).prod.eval x)) =
      ∑ x ∈ g.roots.toFinset, sgn ((l.map q).prod.eval x)) (s : ι → ℤ) :
    (∃ x ∈ f.roots.toFinset, ∀ i, sgn ((p i).eval x) = s i) ↔
      ∃ x ∈ g.roots.toFinset, ∀ i, sgn ((q i).eval x) = s i := by
  rw [← filter_nonempty_iff,← filter_nonempty_iff,← card_pos,← card_pos,sign_counts h s]

/-- For the zero polynomial the remainder loop and the finite root sum
both vanish. This convention concerns the finite list of roots only. -/
theorem twice_sum (f w : ℝ[X]) :
    twice f w = 2 * ∑ x ∈ f.roots.toFinset, sgn (w.eval x) := by
  by_cases hf : f = 0
  · simp [hf,twice,loop]
  exact tarski hf w

theorem sign_determination_twice (h : ∀ l : List ι, l.length ≤ 2 * Fintype.card ι →
    twice f (l.map p).prod = twice g (l.map q).prod) (s : ι → ℤ) :
    (∃ x ∈ f.roots.toFinset, ∀ i, sgn ((p i).eval x) = s i) ↔
      ∃ x ∈ g.roots.toFinset, ∀ i, sgn ((q i).eval x) = s i := by
  refine sign_determination (fun l hl => ?_) s
  have he := h l hl
  rw [twice_sum,twice_sum] at he
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) he

end PlanarHgas.Sturm
