import PlanarHgas.PPEmbed

/-! Polynomial-time programs at a specified counting level. Each call
to a strict majority oracle increases the index by one. Products,
composition and polynomially clocked loops stay at the same level. -/
namespace PlanarHgas.BitModel
open BitWords Polynomial

class Codec (A : Type) [Width A] : Prop where
  roundtrip : ∃ (f : A → Word) (g : Word → A), FP f ∧ FP g ∧ ∀ a, g (f a) = a

open scoped Classical in
inductive DTime : ℕ → {A B : Type} → [Width A] → [Width B] → (A → B) → Prop
  | fp {d A B} [Width A] [Width B] {f : A → B} (h : FP f) : DTime d f
  | comp {d A B C} [Width A] [Width B] [Width C] {g : B → C} {f : A → B}
      (hg : DTime d g) (hf : DTime d f) : DTime d (fun a => g (f a))
  | pair {d A B C} [Width A] [Width B] [Width C] {f : A → B} {g : A → C}
      (hf : DTime d f) (hg : DTime d g) : DTime d (fun a => (f a,g a))
  | iterate {d A B} [Width A] [Width B] [HasFuel A]
      {n : A → ℕ} {z : A → B} {f : A × B → B}
      (hn : Small n) (hz : DTime d z) (hf : DTime d f) (q : ℕ[X])
      (hq : ∀ x k, k ≤ n x → bits ((fun y => f (x,y))^[k] (z x)) ≤ q.eval (bits x)) :
      DTime d (fun x => (fun y => f (x,y))^[n x] (z x))
  | majority {d A} [Width A] [Codec A] {k : A → ℕ} {g : A × ℕ → Bool}
      (hk : Small k) (hg : DTime d g) :
      DTime (d+1) (fun a => decide (2^(k a) < 2 * votes (2^(k a)) (fun i => g (a,i) = true)))

variable {A B C : Type} [Width A] [Width B] [Width C] {d : ℕ} {f g : A → B}

theorem DTime.congr (h : DTime d f) (e : ∀ a, f a = g a) : DTime d g :=
  funext e ▸ h

theorem DTime.map {u : B → C} (h : DTime d f) (hu : FP u) :
    DTime d (fun a => u (f a)) := (DTime.fp hu).comp h

theorem DTime.pre {u : C → A} (h : DTime d f) (hu : FP u) :
    DTime d (fun c => f (u c)) := h.comp (.fp hu)

theorem DTime.cond {c : A → Bool} (hc : DTime d c) (hf : DTime d f) (hg : DTime d g) :
    DTime d (fun a => if c a then f a else g a) :=
  (hc.pair (hf.pair hg)).map (FP.id.fst.cond FP.id.snd.fst FP.id.snd.snd)

end PlanarHgas.BitModel
