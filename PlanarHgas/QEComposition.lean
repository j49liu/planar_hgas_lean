import PlanarHgas.QEExtend
import PlanarHgas.QEScalar

/-!
# Substitution of piecewise rational parameters

If every polynomial test becomes a piecewise rational function after
substitution, its sign still has a finite decision tree. To check this
condition for an extended parameter ring it suffices to check the original
parameter ring and the adjoined coordinates separately.
-/

namespace PlanarHgas.QE

open Sturm

variable {A B C X ι : Type} {R : Subring (A → ℝ)} {S : Subring (B → ℝ)}

/-- Substitute into the tests and then refine each leaf of the original tree. -/
theorem Piece.comp {P : (A → C) → Prop} {Q : (B → C) → Prop} {f : A → C}
    (hf : Piece R P f) (g : B → A) (hg : ∀ p : R, Regular S (fun b => p.val (g b)))
    (hleaf : ∀ v, P v → Piece S Q (fun b => v (g b))) :
    Piece S Q (fun b => f (g b)) := by
  induction hf with
  | leaf h => exact hleaf _ h
  | @branch p u v w _ _ _ hu hv hw =>
    let choose : ℤ → B → C := fun z b =>
      if z = -1 then u (g b) else if z = 1 then w (g b) else v (g b)
    have hc (z : ℤ) : Piece S Q (choose z) := by
      by_cases hl : z = -1
      · simpa only [choose, if_pos hl] using hu
      by_cases hr : z = 1
      · simpa only [choose, if_neg hl, if_pos hr] using hw
      · simpa only [choose, if_neg hl, if_neg hr] using hv
    exact ((hg p).sign.bindPiece choose hc).congr
      (fun b => by simp only [choose,negative_iff,positive_iff])

theorem Disc.comp {f : A → C} (hf : Disc R f) (g : B → A)
    (hg : ∀ p : R, Regular S (fun b => p.val (g b))) :
    Disc S (fun b => f (g b)) := by
  apply Piece.comp hf g hg
  rintro _ ⟨c,rfl⟩
  exact Disc.const S c

theorem Regular.comp {f : A → ℝ} (hf : Regular R f) (g : B → A)
    (hg : ∀ p : R, Regular S (fun b => p.val (g b))) :
    Regular S (fun b => f (g b)) := by
  apply Piece.comp hf g hg
  rintro _ ⟨p,q,rfl⟩
  exact (hg p).div (hg q)

theorem Regular.pullback {f : A → ℝ} (hf : Regular R f) (g : B → A)
    (hg : ∀ p : R, (fun b => p.val (g b)) ∈ S) :
    Regular S (fun b => f (g b)) := hf.comp g (fun p => .of_mem (hg p))

theorem Regular.fst {f : A → ℝ} (hf : Regular R f) :
    Regular (extend R) (fun a => f a.1) := hf.pullback Prod.fst (fun p => extend_fst p.property)

theorem closure_regular {s : Set (A → ℝ)} (g : B → A)
    (hg : ∀ f ∈ s, Regular S (fun b => f (g b)))
    (p : Subring.closure s) : Regular S (fun b => p.val (g b)) := by
  obtain ⟨q,hq⟩ := p
  change Regular S (fun b => q (g b))
  induction hq using Subring.closure_induction with
  | mem f hf => exact hg f hf
  | zero => exact .zero S
  | one => exact .one S
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | neg _ _ h => exact h.neg
  | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂

theorem extendBy_regular {c : ι → X → ℝ} (g : B → A × X)
    (ha : ∀ p : R, Regular S (fun b => p.val (g b).1))
    (hc : ∀ i, Regular S (fun b => c i (g b).2))
    (p : extendBy R c) : Regular S (fun b => p.val (g b)) := by
  refine closure_regular g ?_ p
  rintro _ (⟨p,rfl⟩ | ⟨i,rfl⟩)
  · exact ha p
  · exact hc i

theorem extend_regular (g : B → A × ℝ)
    (ha : ∀ p : R, Regular S (fun b => p.val (g b).1))
    (hx : Regular S (fun b => (g b).2))
    (p : extend R) : Regular S (fun b => p.val (g b)) := by
  refine closure_regular g ?_ p
  rintro _ (⟨p,rfl⟩ | he)
  · exact ha p
  · rw [Set.mem_singleton_iff.mp he]; exact hx

theorem Disc.substitute {f : A × ℝ → C} (hf : Disc (extend R) f)
    {x : A → ℝ} (hx : Regular R x) : Disc R (fun a => f (a,x a)) :=
  hf.comp _ (extend_regular (fun a => (a,x a)) (fun p => .of_mem p.property) hx)

theorem Regular.substitute {f : A × ℝ → ℝ} (hf : Regular (extend R) f)
    {x : A → ℝ} (hx : Regular R x) : Regular R (fun a => f (a,x a)) :=
  hf.comp _ (extend_regular (fun a => (a,x a)) (fun p => .of_mem p.property) hx)

theorem Disc.substitute_coords {c : ι → X → ℝ} {f : A × X → C} (hf : Disc (extendBy R c) f)
    {x : A → X} (hx : ∀ i, Regular R (fun a => c i (x a))) : Disc R (fun a => f (a,x a)) :=
  hf.comp _ (extendBy_regular (fun a => (a,x a)) (fun p => .of_mem p.property) hx)

theorem Regular.substitute_coords {c : ι → X → ℝ} {f : A × X → ℝ} (hf : Regular (extendBy R c) f)
    {x : A → X} (hx : ∀ i, Regular R (fun a => c i (x a))) : Regular R (fun a => f (a,x a)) :=
  hf.comp _ (extendBy_regular (fun a => (a,x a)) (fun p => .of_mem p.property) hx)

end PlanarHgas.QE
