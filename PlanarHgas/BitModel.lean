import PlanarHgas.Stack

/-!
# A typed cost model for binary reductions

The data are bits, binary scalars, pairs, options and lists. Primitive
operations are enumerated below. Each is charged a fourth power of input
and output length, including costs for copying. A list fold charges
every invocation of its body on the actual accumulator and all data
passed to that invocation. In particular, a bounded output length is
insufficient to derive a time bound for a fold.
-/
namespace PlanarHgas.BitModel
open BitWords Polynomial

class Width (A : Type) where
  bits : A → ℕ
  code : A → Word
  short : ∃ c : ℕ, ∀ x, (code x).length ≤ c * (bits x + 1)

export Width (bits)

instance : Width Bool := ⟨fun _ => 1, fun b => [b], 1, fun _ => by simp⟩
instance : Width Unit := ⟨fun _ => 1, fun _ => [], 1, fun _ => by simp⟩
instance : Width ℕ := ⟨fun n => n.size + 1, Nat.bits, 1, fun _ => by
  simp [Nat.size_eq_bits_len]; omega⟩
instance : Width ℤ := ⟨fun z => z.natAbs.size + 2, Stack.int, 1, fun _ => by simp⟩
instance : Width ℚ := ⟨fun q => bits q.num + bits (q.den : ℤ), Stack.rat, 2, fun q => by
  change (Stack.rat q).length ≤ 2 * (q.num.natAbs.size+2+((q.den : ℤ).natAbs.size+2)+1)
  rw [Stack.rat,Stack.length_pair,Stack.length_int,Int.natAbs_natCast,← Nat.size_eq_bits_len q.den]
  omega⟩

instance {A B : Type} [Width A] [Width B] : Width (A × B) :=
  ⟨fun x => bits x.1 + bits x.2,
    fun x => Stack.pair (Width.code x.1) (Width.code x.2), by
      obtain ⟨c,hc⟩ := Width.short (A := A)
      obtain ⟨d,hd⟩ := Width.short (A := B)
      refine ⟨2*c+d+1,fun x => ?_⟩
      rw [Stack.length_pair]
      have h := hc x.1
      have k := hd x.2
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at *
      omega⟩

def optionCode {A : Type} [Width A] : Option A → Word
  | none => []
  | some a => true :: Width.code a

instance {A : Type} [Width A] : Width (Option A) :=
  ⟨fun x => match x with | none => 1 | some y => bits y + 1, optionCode, by
    obtain ⟨c,hc⟩ := Width.short (A := A)
    refine ⟨c+1,fun x => ?_⟩
    cases x with
    | none => exact Nat.zero_le _
    | some y =>
      simp only [optionCode,List.length_cons,Nat.add_mul,Nat.one_mul]
      rw [Nat.mul_add c _ 1]
      have h := hc y
      omega⟩

def listCode {A : Type} [Width A] : List A → Word
  | [] => []
  | a::xs => Stack.pair (Width.code a) (listCode xs)

instance {A : Type} [Width A] : Width (List A) :=
  ⟨fun l => l.length + (l.map bits).sum, listCode, by
    obtain ⟨c,hc⟩ := Width.short (A := A)
    refine ⟨2*c+1,fun l => ?_⟩
    induction l with
    | nil => exact Nat.zero_le _
    | cons x l ih =>
      simp only [listCode,Stack.length_pair,List.length_cons,List.map_cons,List.sum_cons]
      have h := hc x
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at *
      omega⟩

variable {A B D : Type} [Width A] [Width B] [Width D]

@[simp] theorem bits_pair (a : A) (b : B) : bits (a,b) = bits a + bits b := rfl
@[simp] theorem bits_some (a : A) : bits (some a) = bits a + 1 := rfl
@[simp] theorem bits_none : bits (none : Option A) = 1 := rfl
@[simp] theorem bits_nil : bits ([] : List A) = 0 := rfl
@[simp] theorem bits_cons (x : A) (l : List A) : bits (x::l) = bits x + bits l + 1 := by
  change (x::l).length + ((x::l).map bits).sum = bits x + (l.length + (l.map bits).sum) + 1
  simp
  omega

@[simp] theorem bits_append (u v : List A) : bits (u++v) = bits u + bits v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]; omega

theorem length_le (l : List A) : l.length ≤ bits l := Nat.le_add_right ..

theorem bits_mem {x : A} {l : List A} (hx : x ∈ l) : bits x ≤ bits l := by
  obtain ⟨s,t,he⟩ := List.append_of_mem hx
  rw [he,bits_append,bits_cons]
  omega

theorem bits_word (w : Word) : bits w = 2*w.length := by
  induction w with
  | nil => rfl
  | cons b l ih => rw [bits_cons,ih,List.length_cons,show bits b = 1 by rfl]; omega

def uncons {X : Type} : List X → Option (X × List X)
  | [] => none
  | x::xs => some (x,xs)

/-- Primitive data operations. The magnitude conversion reads or writes
a binary block. No primitive accepts a function to run on its inputs. -/
inductive Primitive : {X Y : Type} → [Width X] → [Width Y] → (X → Y) → Prop
  | id {A : Type} [Width A] : Primitive (fun x : A => x)
  | literal {A B : Type} [Width A] [Width B] (b : B) : Primitive (fun _ : A => b)
  | fst {A B : Type} [Width A] [Width B] : Primitive (Prod.fst : A × B → A)
  | snd {A B : Type} [Width A] [Width B] : Primitive (Prod.snd : A × B → B)
  | some {A : Type} [Width A] : Primitive (Option.some : A → Option A)
  | view {A : Type} [Width A] : Primitive (uncons : List A → Option (A × List A))
  | cons {A : Type} [Width A] : Primitive (fun u : A × List A => u.1 :: u.2)
  | append {A : Type} [Width A] : Primitive (fun u : List A × List A => u.1 ++ u.2)
  | neg : Primitive (fun b : Bool => !b)
  | number : Primitive magnitude
  | digits : Primitive natWord
  | int : Primitive (fun u : Bool × ℕ => if u.1 then -(u.2:ℤ) else (u.2:ℤ))
  | sign : Primitive (fun z : ℤ => decide (z < 0))
  | abs : Primitive Int.natAbs
  | incl : Primitive (fun z : ℤ => (z:ℚ))
  | num : Primitive Rat.num
  | den : Primitive Rat.den
  | iadd : Primitive (fun u : ℤ × ℤ => u.1 + u.2)
  | isub : Primitive (fun u : ℤ × ℤ => u.1 - u.2)
  | imul : Primitive (fun u : ℤ × ℤ => u.1 * u.2)
  | idiv : Primitive (fun u : ℤ × ℤ => u.1 / u.2)
  | ilt : Primitive (fun u : ℤ × ℤ => decide (u.1 < u.2))
  | qadd : Primitive (fun u : ℚ × ℚ => u.1 + u.2)
  | qmul : Primitive (fun u : ℚ × ℚ => u.1 * u.2)
  | qdiv : Primitive (fun u : ℚ × ℚ => u.1 / u.2)
  | qlt : Primitive (fun u : ℚ × ℚ => decide (u.1 < u.2))

def charge (f : A → B) (x : A) := (bits x + bits (f x) + 1)^4

def fold (f : A × B × D → D) (x : A) (z : D) (l : List B) : D :=
  l.foldr (fun b d => f (x,b,d)) z

def foldCost (f : A × B × D → D) (t : A × B × D → ℕ) (x : A) (z : D) :
    List B → ℕ
  | [] => 1
  | b :: bs => foldCost f t x z bs + t (x,b,fold f x z bs) + 1

/-- A program and the cost of evaluating it on each input. Branches
only charge the arm taken. Pairing and composition charge one control
step in addition to the costs of the subprograms. -/
inductive Work : {X Y : Type} → [Width X] → [Width Y] → (X → Y) → (X → ℕ) → Prop
  | basic {X Y : Type} [Width X] [Width Y] {f : X → Y} (hf : Primitive f) :
      Work f (charge f)
  | comp {X Y Z : Type} [Width X] [Width Y] [Width Z]
      {f : X → Y} {g : Y → Z} {t u}
      (hf : Work f t) (hg : Work g u) :
      Work (fun x => g (f x)) (fun x => t x + u (f x) + 1)
  | pair {X Y Z : Type} [Width X] [Width Y] [Width Z]
      {f : X → Y} {g : X → Z} {t u}
      (hf : Work f t) (hg : Work g u) :
      Work (fun x => (f x,g x)) (fun x => t x + u x + 1)
  | branch {X Y : Type} [Width X] [Width Y]
      {b : X → Bool} {f g : X → Y} {s t u}
      (hb : Work b s) (hf : Work f t) (hg : Work g u) :
      Work (fun x => if b x then f x else g x)
        (fun x => s x + (if b x then t x else u x) + 1)
  | option {X Y Z : Type} [Width X] [Width Y] [Width Z]
      {b : X → Option Z} {f : X → Y} {g : X × Z → Y} {s t u}
      (hb : Work b s) (hf : Work f t) (hg : Work g u) :
      Work (fun x => (b x).elim (f x) (fun z => g (x,z)))
        (fun x => s x + (b x).elim (t x) (fun z => u (x,z)) + 1)
  | reduce {X Y Z : Type} [Width X] [Width Y] [Width Z] {v : X → List Y}
      {z : X → Z} {f : X × Y × Z → Z} {s t u}
      (hv : Work v s) (hz : Work z t) (hf : Work f u) :
      Work (fun x => fold f x (z x) (v x))
        (fun x => s x + t x + foldCost f u x (z x) (v x) + 1)

/-- A single polynomial bounds both the cost and output width. -/
def FP (f : A → B) : Prop :=
  ∃ (t : A → ℕ) (p : ℕ[X]), Work f t ∧
    ∀ a, t a ≤ p.eval (bits a) ∧ bits (f a) ≤ p.eval (bits a)

def RunsInP (P : Word → Prop) : Prop :=
  ∃ f : Word → Bool, FP f ∧ ∀ w, f w = true ↔ P w

def Reduces (P Q : Word → Prop) : Prop :=
  ∃ f : Word → Word, FP f ∧ ∀ w, P w ↔ Q (f w)

end PlanarHgas.BitModel

