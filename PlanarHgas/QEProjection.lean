import PlanarHgas.QESigns
import PlanarHgas.QEComposition

/-!
# Elimination of a real quantifier

Each test in the enlarged ring becomes a univariate polynomial whose
coefficients depend on the remaining parameters. Parameters with the
same realizable sign patterns have the same answer to the existential
question. Repeated application eliminates any finite block of variables.
-/

namespace PlanarHgas.QE
open Polynomial Sturm
noncomputable section
variable {A : Type} {R : Subring (A → ℝ)}

theorem Family.variableX (R : Subring (A → ℝ)) : Family R (fun _ => X) := by
  simpa using Family.Xpow R 1

theorem polynomial_on_line (q : extend R) :
    ∃ p : A → ℝ[X], Family R p ∧ ∀ a x, (p a).eval x = q.val (a,x) := by
  obtain ⟨u,hu⟩ := q
  change ∃ p : A → ℝ[X], Family R p ∧ ∀ a x, (p a).eval x = u (a,x)
  unfold extend at hu
  induction hu using Subring.closure_induction with
  | mem f hf =>
    rcases hf with ⟨g,rfl⟩ | h
    · exact ⟨_,Family.constant (Regular.of_mem g.property),fun _ _ => eval_C⟩
    · have h' : f = Prod.snd := h
      subst f
      exact ⟨_,Family.variableX R,fun _ _ => eval_X⟩
  | zero => exact ⟨_,Family.zero R,fun _ _ => eval_zero⟩
  | one => exact ⟨_,Family.one R,fun _ _ => eval_one⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨p,hp,he⟩ := ih
    obtain ⟨q,hq,hf⟩ := jh
    exact ⟨_,hp.add hq,by simp [he,hf]⟩
  | neg _ _ ih =>
    obtain ⟨p,hp,he⟩ := ih
    exact ⟨_,hp.neg,by simp [he]⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨p,hp,he⟩ := ih
    obtain ⟨q,hq,hf⟩ := jh
    exact ⟨_,hp.mul hq,by simp [he,hf]⟩

theorem projects : Projects := by
  classical
  intro A R P hP
  obtain ⟨s,hs⟩ := hP.tests
  choose p hp he using fun i : s => polynomial_on_line i.val
  let polys := fun a i => p i a
  have h := Family.patterns (p := polys) hp
  apply h.factor
  have transfer (a b : A) (hab : (fun t : s → ℤ =>
      ∃ x : ℝ, ∀ i, sgn ((polys a i).eval x) = t i) =
      (fun t : s → ℤ => ∃ x : ℝ, ∀ i, sgn ((polys b i).eval x) = t i)) :
      (∃ x, P (a,x)) → ∃ x, P (b,x) := by
    rintro ⟨x,hx⟩
    let t := fun i => sgn ((polys a i).eval x)
    obtain ⟨y,hy⟩ := (congrFun hab t).mp ⟨x,fun _ => rfl⟩
    refine ⟨y,(hs (a,x) (b,y) ?_).mp hx⟩
    intro q hq
    let i : s := ⟨q,hq⟩
    have hj : sgn ((p i b).eval y) = sgn ((p i a).eval x) := hy i
    rw [he,he] at hj
    exact hj.symm
  intro a b hab
  exact propext ⟨transfer a b hab,transfer b a hab.symm⟩

theorem Disc.exists_real {P : A × ℝ → Prop} (h : Disc (extend R) P) :
    Disc R (fun a => ∃ x, P (a,x)) := projects h

end
end PlanarHgas.QE
