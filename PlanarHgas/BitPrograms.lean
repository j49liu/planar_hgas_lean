import PlanarHgas.BitModel

/-! Composition of bit-costed programs, including data-dependent branches. -/
namespace PlanarHgas.BitModel
open BitWords Polynomial

variable {A B D : Type} [Width A] [Width B] [Width D]
variable {f : A → B}

theorem poly_mono (p : ℕ[X]) {i j : ℕ} (h : i ≤ j) : p.eval i ≤ p.eval j := by
  rw [eval_eq_sum_range,eval_eq_sum_range]
  exact Finset.sum_le_sum (fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k))

theorem FP.basic (hf : Primitive f) (p : ℕ[X]) (hp : ∀ x, bits (f x) ≤ p.eval (bits x)) :
    FP f := by
  refine ⟨_,(X + p + 1)^4 + p,.basic hf,fun x => ?_⟩
  simp only [eval_add,eval_pow,eval_X,eval_one]
  exact ⟨(Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.add_le_add_left (hp x) _) _) 4).trans (Nat.le_add_right ..),
    (hp x).trans (Nat.le_add_left ..)⟩

theorem FP.id : FP (fun a : A => a) := .basic .id X (by simp)

theorem FP.const (b : B) : FP (fun _ : A => b) := .basic (.literal b) (C (bits b)) (by simp)

theorem FP.congr (hf : FP f) {g : A → B} (h : ∀ x, f x = g x) : FP g := funext h ▸ hf

theorem FP.comp {g : B → D} (hg : FP g) (hf : FP f) : FP (fun x => g (f x)) := by
  obtain ⟨t,p,ht,hp⟩ := hf
  obtain ⟨u,q,hu,hq⟩ := hg
  refine ⟨_,p + q.comp p + 1,.comp ht hu,fun x => ?_⟩
  simp only [eval_add,eval_comp,eval_one]
  obtain ⟨ht',hf'⟩ := hp x
  obtain ⟨hu',hg'⟩ := hq (f x)
  have := poly_mono q hf'
  omega

theorem FP.pair {g : A → D} (hf : FP f) (hg : FP g) :
    FP (fun a => (f a,g a)) := by
  obtain ⟨t,p,ht,hp⟩ := hf
  obtain ⟨u,q,hu,hq⟩ := hg
  refine ⟨_,p + q + 1,.pair ht hu,fun x => ?_⟩
  simp only [eval_add,eval_one,bits_pair]
  have := hp x
  have := hq x
  omega

theorem FP.fst {g : A → B × D} (hg : FP g) : FP (fun x => (g x).1) := by
  exact (FP.basic (f := Prod.fst) .fst X (fun ⟨b,d⟩ => by simp)).comp hg

theorem FP.snd {g : A → B × D} (hg : FP g) : FP (fun x => (g x).2) := by
  exact (FP.basic (f := Prod.snd) .snd X (fun ⟨b,d⟩ => by simp)).comp hg

theorem FP.cond {g : A → B} {b : A → Bool} (hb : FP b) (hf : FP f) (hg : FP g) :
    FP (fun x => if b x then f x else g x) := by
  obtain ⟨s,l,hs,hl⟩ := hb
  obtain ⟨t,p,ht,hp⟩ := hf
  obtain ⟨u,q,hu,hq⟩ := hg
  refine ⟨_,l+p+q+1,.branch hs ht hu,fun x => ?_⟩
  simp only [eval_add,eval_one]
  have := hl x
  have := hp x
  have := hq x
  split <;> omega

theorem FP.option {b : A → Option D} {g : A × D → B} (hb : FP b) (hf : FP f) (hg : FP g) :
    FP (fun x => (b x).elim (f x) (fun y => g (x,y))) := by
  obtain ⟨s,l,hs,hl⟩ := hb
  obtain ⟨t,p,ht,hp⟩ := hf
  obtain ⟨u,q,hu,hq⟩ := hg
  refine ⟨_,l+p+q.comp (X+l)+1,.option hs ht hu,fun x => ?_⟩
  simp only [eval_add,eval_one,eval_comp,eval_X]
  obtain ⟨hb',hl'⟩ := hl x
  cases he : b x with
  | none =>
    have := hp x
    simp only [Option.elim_none]
    omega
  | some z =>
    rw [he,bits_some] at hl'
    have := hq (x,z)
    have hh := poly_mono q (show bits (x,z) ≤ bits x + l.eval (bits x) by rw [bits_pair]; omega)
    simp only [Option.elim_some]
    omega

theorem FP.some (hf : FP f) : FP (fun a => some (f a)) :=
  (FP.basic .some (X+1) (by simp)).comp hf

theorem FP.uncons {g : A → List B} (hg : FP g) :
    FP (fun a => BitModel.uncons (g a)) := by
  have h : FP (BitModel.uncons : List B → Option (B × List B)) :=
    .basic .view (X+1) (by intro x; cases x <;> simp [BitModel.uncons])
  exact h.comp hg

theorem FP.cons {g : A → List B} (hf : FP f) (hg : FP g) :
    FP (fun a => f a :: g a) :=
  (FP.basic .cons (X+1) (fun ⟨_,_⟩ => by simp)).comp (hf.pair hg)

end PlanarHgas.BitModel
