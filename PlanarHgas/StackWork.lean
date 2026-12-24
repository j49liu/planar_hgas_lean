import PlanarHgas.StackPrimitive

/-! Simulation of the high-level work relation. Branch restrictions retain
only the selected arm. A fold body sees the actual suffix accumulator. -/
namespace PlanarHgas.BitModel
open Stack BitWords Width Polynomial

variable {A B D : Type} [Width A] [Width B] [Width D]
variable {s t u : A → ℕ} {f g : A → B}

private theorem build_branch {b : A → Bool}
    (hb : Build s code (fun a => code (b a))) (hf : Build t code (fun a => code (f a)))
    (hg : Build u code (fun a => code (g a))) :
    Build (fun a => s a + (if b a then t a else u a) + 1) code
      (fun a => code (if b a then f a else g a)) := by
  apply Build.branch (b := b) (hb.param (.le (fun _ => by omega)))
  · apply Build.congr ((hf.reindex Subtype.val).param _)
    · exact fun a => by rw [if_pos a.property]
    · exact .le (fun a => by rw [if_pos a.property]; omega)
  · apply Build.congr ((hg.reindex Subtype.val).param _)
    · exact fun a => by simp [a.property]
    · exact .le (fun a => by simp [a.property]; omega)

private theorem build_option {b : A → Option D} {g : A × D → B} {u : A × D → ℕ}
    (hb : Build s code (fun a => code (b a))) (hf : Build t code (fun a => code (f a)))
    (hg : Build u code (fun a => code (g a))) :
    Build (fun a => s a + (b a).elim (t a) (fun d => u (a,d)) + 1) code
      (fun a => code ((b a).elim (f a) (fun d => g (a,d)))) := by
  let n := fun a => s a + (b a).elim (t a) (fun d => u (a,d)) + 1
  have h := hb.param (m := n) (.le (fun _ => by unfold n; omega))
  have he : ∀ a, (code (b a)).isEmpty = (b a).isNone := by
    intro a
    cases b a <;> rfl
  apply Build.branch (b := fun a => (b a).isNone)
    (h.isEmpty.congr (fun a => congrArg (fun x => [x]) (he a)))
  · have hn (a : {a // (b a).isNone = true}) := Option.isNone_iff_eq_none.mp a.property
    apply Build.congr ((hf.reindex Subtype.val).param _)
    · exact fun a => by rw [hn a]; rfl
    · apply Small.le
      intro a
      unfold n
      rw [hn a,Option.elim_none]
      omega
  · let T := {a // (b a).isNone = false}
    have he' (a : T) : ∃ d, b a.val = some d := by
      have ht := a.property
      cases e : b a.val <;> simp_all
    let d := fun a => (he' a).choose
    have hd (a : T) : b a.val = some (d a) := (he' a).choose_spec
    have ha : Build (fun a : T => n a.val) (fun a => code a.val) (fun a => code (d a)) := by
      apply ((h.reindex Subtype.val).tail).congr
      intro a
      rw [hd a]
      rfl
    have hx := (Build.id ha.input).pair ha
    apply hx.trans
    apply Build.congr ((hg.reindex (fun a : T => (a.val,d a))).param _)
    · exact fun a => by rw [hd a]; rfl
    · apply Small.le
      intro a
      unfold n
      rw [hd a,Option.elim_some]
      omega

omit [Width A] [Width B] [Width D] in
private theorem fold_charge (f : A × B × D → D) (r : A × B × D → ℕ)
    (a : A) (z : D) {x : B} {s l : List B} (h : x::s <:+ l) :
    r (a,x,fold f a z s) ≤ foldCost f r a z l := by
  obtain ⟨ys,rfl⟩ := h
  induction ys with
  | nil => rw [List.nil_append,foldCost]; omega
  | cons y ys ih => rw [List.cons_append,foldCost]; omega

private theorem build_reduce {l : A → List B} {z : A → D}
    {g : A × B × D → D} {r : A × B × D → ℕ}
    (hl : Build s code (fun a => code (l a))) (hz : Build t code (fun a => code (z a)))
    (hg : Build r code (fun a => code (g a))) :
    Build (fun a => s a + t a + foldCost g r a (z a) (l a) + 1) code
      (fun a => code (fold g a (z a) (l a))) := by
  simp only [code_stream] at hl
  apply Build.foldr (f := fun a b d => g (a,b,d))
    (hl.param (.le (fun _ => by omega))) (hz.param (.le (fun _ => by omega)))
  apply (hg.reindex (fun v : Tail l => (v.val.1,v.val.2.1,fold g v.val.1 (z v.val.1) v.val.2.2))).param
  apply Small.le
  intro v
  have := fold_charge g r v.val.1 (z v.val.1) v.property
  omega

theorem Work.build (h : Work f t) : Build t code (fun x => code (f x)) := by
  induction h with
  | basic hf =>
    apply hf.build.param
    apply code_small
    apply Small.le
    intro a
    unfold charge
    exact le_trans (by omega) (Nat.le_self_pow (by decide) _)
  | @comp _ _ _ _ _ _ f _ _ _ _ _ ih ig =>
    exact (ih.param (.le (fun _ => by omega))).trans
      ((ig.reindex f).param (.le (fun _ => by omega)))
  | pair _ _ ih ig =>
    exact (ih.param (.le (fun _ => by omega))).pair (ig.param (.le (fun _ => by omega)))
  | branch _ _ _ ib ih ig => exact build_branch ib ih ig
  | option _ _ _ ib ih ig => exact build_option ib ih ig
  | reduce _ _ _ il iz ig => exact build_reduce il iz ig

theorem Work.machine (h : Work f t) :
    ∃ (p : Cmd 1 1) (q : ℕ[X]), ∀ a, p.Runs [code a] [code (f a)] (q.eval (t a)) :=
  h.build.program

end PlanarHgas.BitModel
