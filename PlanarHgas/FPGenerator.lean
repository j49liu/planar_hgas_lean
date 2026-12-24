import PlanarHgas.FPEmitCode

/-! Rational gate generation in the typed binary model.
L bounds each list in the data, independently of the code. W controls
scalar widths and grows with the length of the emitted program. -/

namespace PlanarHgas.BitModel.Builder

open Polynomial Slp
abbrev Tape := List RatGate
abbrev Gen (A : Type) := StateM Tape A
abbrev Clock := List Unit

class Frame (A : Type) [Width A] where
  ok : ℕ → ℕ → A → Prop
  init : ∀ {l w : ℕ} {x : A}, bits x ≤ l → bits x ≤ w → ok l w x
  wide : ∀ {l w v : ℕ} {x : A}, ok l w x → l ≤ v → ok v w x
  mono : ∀ {l w v : ℕ} {x : A}, ok l w x → w ≤ v → ok l v x
  bound : ∃ p : ℕ[X], ∀ {l w : ℕ} {x : A}, ok l w x → bits x ≤ p.eval (l+w)

export Frame (ok)

instance : Frame Unit where
  ok _ _ _ := True
  init _ _ := trivial
  wide _ _ := trivial
  mono _ _ := trivial
  bound := ⟨1,fun _ => by rw [eval_one]; exact le_rfl⟩

instance : Frame Bool where
  ok _ _ _ := True
  init _ _ := trivial
  wide _ _ := trivial
  mono _ _ := trivial
  bound := ⟨1,fun _ => by rw [eval_one]; exact le_rfl⟩

instance : Frame ℕ where
  ok _ w x := x.size ≤ w
  init _ h := (Nat.le_succ _).trans h
  wide h _ := h
  mono h e := h.trans e
  bound := ⟨X+1,fun {l w x} h => by
    rw [bits_nat,eval_add,eval_X,eval_one]
    exact Nat.succ_le_succ (h.trans (Nat.le_add_left _ _))⟩

instance : Frame ℤ where
  ok _ w x := x.natAbs.size ≤ w
  init _ h := (Nat.le_add_right _ _).trans h
  wide h _ := h
  mono h e := h.trans e
  bound := ⟨X+C 2,fun {l w x} h => by
    rw [bits_int,eval_add,eval_X,eval_C]
    exact Nat.add_le_add_right (h.trans (Nat.le_add_left _ _)) _⟩

variable {A B D E : Type} [Width A] [Width B] [Width D] [Width E]
  [Frame A] [Frame B] [Frame D] [Frame E]

instance : Frame (A × B) where
  ok l w x := ok l w x.1 ∧ ok l w x.2
  init h k := ⟨Frame.init ((Nat.le_add_right _ _).trans h) ((Nat.le_add_right _ _).trans k),
    Frame.init ((Nat.le_add_left _ _).trans h) ((Nat.le_add_left _ _).trans k)⟩
  wide h e := ⟨Frame.wide h.1 e,Frame.wide h.2 e⟩
  mono h e := ⟨Frame.mono h.1 e,Frame.mono h.2 e⟩
  bound := by
    obtain ⟨p,hp⟩ := Frame.bound (A := A)
    obtain ⟨q,hq⟩ := Frame.bound (A := B)
    exact ⟨p+q,fun {l w x} h => by rw [eval_add]; exact Nat.add_le_add (hp h.1) (hq h.2)⟩

instance : Frame (List A) where
  ok l w x := x.length ≤ l ∧ ∀ z ∈ x, ok l w z
  init h k := ⟨(length_le _).trans h,fun _ hz =>
    Frame.init ((bits_mem hz).trans h) ((bits_mem hz).trans k)⟩
  wide h e := ⟨h.1.trans e,fun _ hz => Frame.wide (h.2 _ hz) e⟩
  mono h e := ⟨h.1,fun _ hz => Frame.mono (h.2 _ hz) e⟩
  bound := by
    obtain ⟨p,hp⟩ := Frame.bound (A := A)
    refine ⟨X*(p+1),fun {l w x} h => ?_⟩
    rw [eval_mul,eval_X,eval_add,eval_one]
    have hh := bits_map_le (f := id) x (k := p.eval (l+w)) (fun _ hz => hp (h.2 _ hz))
    rw [List.map_id_fun] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (h.1.trans (Nat.le_add_right _ _)))

def clean (l w : ℕ) (s : Tape) := ∀ g ∈ s, ok l (w+s.length) g

structure Tracks (l w : ℕ) (s : Tape) (b : B × Tape) (n : ℕ) : Prop where
  grows : s.length ≤ b.2.length
  cost : b.2.length ≤ s.length+n
  tape : clean l w b.2
  val : ok l (w+b.2.length) b.1

structure Safe (f : A → B) : Prop where
  fp : FP f
  val : ∀ {l w : ℕ} {x : A}, ok l w x → ok l w (f x)

structure Build (f : A → Gen B) : Prop where
  fp : FP (B := B × Tape) (fun t : A × Tape => f t.1 t.2)
  cost : ∃ p : ℕ[X], ∀ {l w : ℕ} {x : A} {s : Tape}, ok l (w+s.length) x →
    clean l w s → Tracks l w s (f x s) (p.eval l)

variable {f : A → B} {g : A → D} {c : A → Gen B}

theorem Safe.id : Safe (fun a : A => a) := ⟨.id,fun h => h⟩
theorem Safe.comp {h : B → D} (hh : Safe h) (hf : Safe f) : Safe (fun x => h (f x)) :=
  ⟨hh.fp.comp hf.fp, fun h => hh.val (hf.val h)⟩
theorem Safe.pair (hf : Safe f) (hg : Safe g) : Safe (fun x => (f x,g x)) :=
  ⟨hf.fp.pair hg.fp, fun h => ⟨hf.val h,hg.val h⟩⟩
theorem Safe.fst {f : A → B × D} (hf : Safe f) : Safe (fun x => (f x).1) :=
  ⟨hf.fp.fst,fun h => (hf.val h).1⟩
theorem Safe.snd {f : A → B × D} (hf : Safe f) : Safe (fun x => (f x).2) :=
  ⟨hf.fp.snd,fun h => (hf.val h).2⟩

theorem Safe.nil : Safe (fun _ : A => ([] : List B)) :=
  ⟨.const _,fun _ => ⟨Nat.zero_le _,by simp⟩⟩
theorem Safe.unit : Safe (fun _ : A => ()) := ⟨.const _,fun _ => trivial⟩
theorem Safe.zero : Safe (fun _ : A => (0:ℕ)) := ⟨.const _,fun _ => Nat.zero_le _⟩

theorem Safe.pure (hf : Safe f) : Build (fun x => Pure.pure (f x)) :=
  ⟨(hf.fp.comp FP.id.fst).pair FP.id.snd,0,fun hx hs =>
    ⟨le_rfl,Nat.le_add_right _ _,hs,hf.val hx⟩⟩

theorem Build.comp {c : B → Gen D} (hc : Build c) (hf : Safe f) :
    Build (fun x => c (f x)) := by
  obtain ⟨p,hp⟩ := hc.cost
  exact ⟨hc.fp.comp ((hf.fp.comp FP.id.fst).pair FP.id.snd),p,fun h => hp (hf.val h)⟩

theorem Build.bind {d : A × B → Gen D} (hc : Build c) (hd : Build d) :
    Build (fun x => c x >>= fun y => d (x,y)) := by
  obtain ⟨p,hp⟩ := hc.cost
  obtain ⟨q,hq⟩ := hd.cost
  refine ⟨hd.fp.comp ((FP.id.fst.pair hc.fp.fst).pair hc.fp.snd),p+q,?_⟩
  intro l w x s hx hs
  have ht := hp hx hs
  have hu := hq (x := (x,(c x s).1))
    ⟨Frame.mono hx (Nat.add_le_add_left ht.grows _),ht.val⟩ ht.tape
  rw [eval_add]
  exact ⟨ht.grows.trans hu.grows,hu.cost.trans
    ((Nat.add_le_add_right ht.cost _).trans_eq (Nat.add_assoc ..)),hu.tape,hu.val⟩

theorem Build.map {d : A × B → D} (hc : Build c) (hd : Safe d) :
    Build (fun x => c x >>= fun y => pure (d (x,y))) := hc.bind hd.pure

theorem Build.cond {d : A → Gen B} {b : A → Bool} (hb : FP b) (hc : Build c) (hd : Build d) :
    Build (fun x => if b x then c x else d x) := by
  obtain ⟨p,hp⟩ := hc.cost
  obtain ⟨q,hq⟩ := hd.cost
  refine ⟨((hb.comp FP.id.fst).cond hc.fp hd.fp).congr ?_,p+q,?_⟩
  · rintro ⟨x,s⟩; dsimp only; split <;> rfl
  intro l w x s hx hs
  rw [eval_add]
  split
  · have h := hp hx hs
    exact ⟨h.grows,h.cost.trans (by omega),h.tape,h.val⟩
  have h := hq hx hs
  exact ⟨h.grows,h.cost.trans (by omega),h.tape,h.val⟩

end PlanarHgas.BitModel.Builder
