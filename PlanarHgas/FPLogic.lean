import PlanarHgas.FPFields

/-! Closure rules for decisions and reductions on binary words. -/
namespace PlanarHgas.BitModel
open BitWords

variable {A : Type} [Width A] {f g : A → Bool}

theorem FP.not (hf : FP f) : FP (fun x => !(f x)) :=
  (hf.cond (.const false) (.const true)).congr (by intro x; cases f x <;> rfl)

theorem FP.or (hf : FP f) (hg : FP g) : FP (fun x => f x || g x) :=
  (hf.cond (.const true) hg).congr (by intro x; cases f x <;> rfl)

theorem FP.odd {n : A → ℕ} (hn : FP n) : FP (fun x => decide (Odd (n x))) :=
  ((hn.nmod (.const 2)).neq (.const 1)).congr (by simp [Nat.odd_iff])

variable {P Q R : Word → Prop}

theorem Reduces.refl (P : Word → Prop) : Reduces P P :=
  ⟨_,FP.id,fun _ => Iff.rfl⟩

theorem Reduces.trans (h : Reduces P Q) (k : Reduces Q R) : Reduces P R := by
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨v,hv,d⟩ := k
  exact ⟨_,hv.comp hu,fun w => (e w).trans (d _)⟩

theorem Reduces.inP (h : Reduces P Q) (k : RunsInP Q) : RunsInP P := by
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨v,hv,d⟩ := k
  exact ⟨_,hv.comp hu,fun w => (d _).trans (e w).symm⟩

theorem RunsInP.not (h : RunsInP P) : RunsInP (fun w => ¬P w) := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨_,hu.not,by simp [← e]⟩

end PlanarHgas.BitModel
