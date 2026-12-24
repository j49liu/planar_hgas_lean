import PlanarHgas.Stack

/-! A finite program on binary registers. The two indices of a command count
the live registers on entry and exit. A loop branches on the popped bit.
Under a command, a stack can be kept aside by changing the static register
names. No command reads a whole word in one step. -/
namespace PlanarHgas.Stack
open BitWords

inductive Cmd : ℕ → ℕ → Type
  | skip {i : ℕ} : Cmd i i
  | seq {i j k : ℕ} : Cmd i j → Cmd j k → Cmd i k
  | under {i j : ℕ} : Cmd i j → Cmd (i+1) (j+1)
  | new {i : ℕ} : Cmd i (i+1)
  | free {i : ℕ} : Cmd (i+1) i
  | swap {i : ℕ} : Cmd (i+2) (i+2)
  | push {i : ℕ} : Bool → Cmd (i+1) (i+1)
  | pop {i j : ℕ} : Cmd (i+1) j → (Bool → Cmd (i+1) j) → Cmd (i+1) j
  | loop {i : ℕ} : (Bool → Bool) → (Bool → Cmd (i+1) (i+1)) → Cmd (i+1) (i+1)

namespace Cmd
section
variable {i j k : ℕ}

def registers : {i j : ℕ} → Cmd i j → ℕ
  | i, _, .skip => i
  | _, _, .seq p q => max p.registers q.registers
  | _, _, .under p => p.registers + 1
  | i, _, .new => i+1
  | _, j, .free => j+1
  | _, _, @swap i => i+2
  | _, _, @push i _ => i+1
  | _, _, .pop e f => max e.registers (max (f false).registers (f true).registers)
  | _, _, .loop _ f => max (f false).registers (f true).registers

theorem registers_le (p : Cmd i j) : i ≤ p.registers ∧ j ≤ p.registers := by
  induction p with
  | skip | new | free | swap | push => simp [registers]
  | seq p q hp hq => rw [registers]; omega
  | under p hp => rw [registers]; omega
  | pop e f he hf => rw [registers]; omega
  | loop t f hf => have := hf false; rw [registers]; omega

end

inductive Steps : {i j : ℕ} → Cmd i j → List Word → List Word → ℕ → Prop
  | skip {x} : Steps (.skip : Cmd i i) x x 0
  | seq {p : Cmd i j} {q : Cmd j k} {x y z t u}
      (h : Steps p x y t) (g : Steps q y z u) : Steps (p.seq q) x z (t+u)
  | under {p : Cmd i j} {x y t} (w) (h : Steps p x y t) :
      Steps p.under (w::x) (w::y) t
  | new {x} : Steps (.new : Cmd i (i+1)) x ([]::x) 1
  | free {x} : Steps (.free : Cmd (i+1) i) ([]::x) x 1
  | swap {x y s} : Steps (.swap : Cmd (i+2) (i+2)) (x::y::s) (y::x::s) 1
  | push {b x s} : Steps (.push b : Cmd (i+1) (i+1)) (x::s) ((b::x)::s) 1
  | empty {e : Cmd (i+1) j} {f x y t} (h : Steps e ([]::x) y t) :
      Steps (.pop e f) ([]::x) y (t+1)
  | bit {e : Cmd (i+1) j} {f : Bool → Cmd (i+1) j} {b w x y t}
      (h : Steps (f b) (w::x) y t) : Steps (.pop e f) ((b::w)::x) y (t+1)
  | done {c} {f : Bool → Cmd (i+1) (i+1)} {x} : Steps (.loop c f) ([]::x) ([]::x) 1
  | stop {c : Bool → Bool} {f : Bool → Cmd (i+1) (i+1)} {b w x} (h : c b = false) :
      Steps (.loop c f) ((b::w)::x) (w::x) 1
  | again {c : Bool → Bool} {f : Bool → Cmd (i+1) (i+1)} {b w x y z t u}
      (hc : c b = true) (h : Steps (f b) (w::x) y t) (g : Steps (.loop c f) y z u) :
      Steps (.loop c f) ((b::w)::x) z (t+u+1)

variable {i j k : ℕ}

theorem Steps.length {p : Cmd i j} {x y t} (h : p.Steps x y t) (hx : x.length = i) :
    y.length = j := by
  induction h <;> (try simp only [List.length_cons] at *) <;> grind

def weight (xs : List Word) := (xs.map List.length).sum
@[simp] theorem weight_nil : weight [] = 0 := rfl
@[simp] theorem weight_cons (x : Word) (xs : List Word) :
    weight (x::xs) = x.length + weight xs := by simp [weight]

theorem Steps.growth {p : Cmd i j} {x y t} (h : p.Steps x y t) :
    weight y ≤ weight x + t := by
  induction h <;> (try simp only [weight_cons,List.length_cons,List.length_nil] at *) <;> omega

theorem Steps.deterministic {p : Cmd i j} {x y t} (h : p.Steps x y t) :
    ∀ {z u}, p.Steps x z u → y = z ∧ t = u := by
  induction h <;> intro z' u' g' <;> cases g' <;> grind

def Runs (p : Cmd i j) (x y : List Word) (t : ℕ) := ∃ s ≤ t, p.Steps x y s

namespace Runs
variable {p : Cmd i j} {q : Cmd j k} {x y z : List Word} {t u : ℕ}
theorem mono (h : p.Runs x y t) (ht : t ≤ u) : p.Runs x y u := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s,hs.trans ht,h⟩

theorem growth (h : p.Runs x y t) : weight y ≤ weight x + t := by
  obtain ⟨s,hs,h⟩ := h
  exact h.growth.trans (Nat.add_le_add_left hs _)

theorem seq (h : p.Runs x y t) (g : q.Runs y z u) : (p.seq q).Runs x z (t+u) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  exact ⟨_,Nat.add_le_add ha hb,h.seq g⟩

theorem under (h : p.Runs x y t) (w) : p.under.Runs (w::x) (w::y) t := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s,hs,h.under w⟩

theorem skip : Runs (.skip : Cmd i i) x x 0 := ⟨_,le_rfl,.skip⟩
theorem new : Runs (.new : Cmd i (i+1)) x ([]::x) 1 := ⟨_,le_rfl,.new⟩
theorem free : Runs (.free : Cmd (i+1) i) ([]::x) x 1 := ⟨_,le_rfl,.free⟩
theorem swap {a b} : Runs (.swap : Cmd (i+2) (i+2)) (a::b::x) (b::a::x) 1 := ⟨_,le_rfl,.swap⟩
theorem push {b w} : Runs (.push b : Cmd (i+1) (i+1)) (w::x) ((b::w)::x) 1 := ⟨_,le_rfl,.push⟩
theorem empty {e : Cmd (i+1) j} {f} (h : e.Runs ([]::x) y t) :
    Runs (.pop e f) ([]::x) y (t+1) := by
  obtain ⟨_,ht,h⟩ := h
  exact ⟨_,Nat.add_le_add_right ht _,.empty h⟩
theorem bit {e : Cmd (i+1) j} {f : Bool → Cmd (i+1) j} {b w}
    (h : Runs (f b) (w::x) y t) : Runs (.pop e f) ((b::w)::x) y (t+1) := by
  obtain ⟨_,ht,h⟩ := h
  exact ⟨_,Nat.add_le_add_right ht _,.bit h⟩

variable {c : Bool → Bool} {f : Bool → Cmd (i+1) (i+1)} {b : Bool} {w : Word}
theorem done : Runs (.loop c f) ([]::x) ([]::x) 1 := ⟨_,le_rfl,.done⟩
theorem stop (h : c b = false) : Runs (.loop c f) ((b::w)::x) (w::x) 1 := ⟨_,le_rfl,.stop h⟩
theorem again (hc : c b = true) (h : Runs (f b) (w::x) y t)
    (g : Runs (.loop c f) y z u) : Runs (.loop c f) ((b::w)::x) z (t+u+1) := by
  obtain ⟨_,ht,h⟩ := h
  obtain ⟨_,hu,g⟩ := g
  exact ⟨_,Nat.add_le_add_right (Nat.add_le_add ht hu) _,.again hc h g⟩

end Runs
end Cmd
end PlanarHgas.Stack
