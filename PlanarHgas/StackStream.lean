import PlanarHgas.StackBound

/-! List encodings and linear-time stack operations for traversal. -/
namespace PlanarHgas.Stack
open BitWords Cmd

variable {A B : Type}
def stream (e : B → Word) (xs : List B) := pack (xs.map e)

@[simp] theorem stream_nil (e : B → Word) : stream e [] = [] := rfl
theorem stream_cons (e : B → Word) (x : B) (xs : List B) :
    stream e (x::xs) = pair (e x) (stream e xs) := rfl

@[simp] theorem stream_reverse (e : B → Word) (xs : List B) :
    (stream e xs.reverse).length = (stream e xs).length := by
  simp [stream,length_pack]

theorem stream_length (e : B → Word) (xs : List B) : xs.length ≤ (stream e xs).length := by
  simp [stream,length_pack]

theorem stream_mem {e : B → Word} {xs : List B} {x : B} (h : x ∈ xs) :
    (e x).length ≤ (stream e xs).length := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    rw [stream_cons,length_pair]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · exact (ih h).trans (Nat.le_add_left ..)

def binary (w : Word) := stream (fun b => [b]) w
theorem binary_flat (w : Word) : binary w = w.flatMap (fun b => [true,b,false]) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: b :: false :: binary w = _
    simp [ih]

namespace Cmd
variable {i : ℕ} {s : List Word}

def packBits : Cmd (i+1) (i+1) :=
  rev.seq (insert.seq (transfer (fun b => [true,b,false])))

theorem packBits_runs (w : Word) :
    Runs (i := i+1) packBits (w::s) (binary w::s) (6*w.length+8) := by
  have h := (rev_runs (i := i) (s := s) w).seq (insert_runs.seq
    (transfer_runs w.reverse [] (fun b => [true,b,false]) 3 (fun _ => le_rfl)))
  rw [List.reverse_reverse,List.length_reverse,List.append_nil,← binary_flat] at h
  exact h.mono (by omega)

def unpackBits : Cmd (i+1) (i+1) :=
  insert.seq ((loop (fun _ => true) (fun _ =>
    pop skip (fun b => pop skip (fun _ => (push b).under)))).seq (free.seq rev))

theorem unpackBits_runs (w : Word) :
    Runs (i := i+1) unpackBits (binary w::s) (w::s) (6*w.length+8) := by
  have h (a : Word) : Runs (i := i+2)
      (loop (fun _ => true) (fun _ => pop skip (fun b => pop skip (fun _ => (push b).under))))
      (binary w::a::s) ([]::(w.reverse++a)::s) (4*w.length+1) := by
    induction w generalizing a with
    | nil => exact .done
    | cons b w ih =>
      change Runs _ ((true::b::false::binary w)::a::s) _ _
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        Nat.mul_add,Nat.mul_one]
      exact (Runs.again (b := true) rfl
        (Runs.bit (b := b) (Runs.bit (b := false) (Runs.push.under _)))
        (ih (b::a))).mono (by omega)
  have hs := h []
  rw [List.append_nil] at hs
  have ht := insert_runs.seq (hs.seq (Runs.free.seq (rev_runs _)))
  rw [List.reverse_reverse,List.length_reverse] at ht
  exact ht.mono (by omega)

def streamBody (b : Bool) : Cmd (i+2) (i+2) :=
  (push b).seq (separate.seq (swap.seq join.under))

def revStream : Cmd (i+1) (i+1) :=
  insert.seq ((loop (fun _ => true) streamBody).seq free)

theorem nonempty_pair (v w : Word) : ∃ b r, pair v w = b::r := by
  cases v with
  | nil => exact ⟨false,w,rfl⟩
  | cons b v => exact ⟨true,b::pair v w,rfl⟩

theorem revStream_runs (e : B → Word) (xs : List B) : Runs (i := i+1) revStream
    (stream e xs :: s) (stream e xs.reverse :: s) (18*(stream e xs).length+4) := by
  have h (ys : List B) : Runs (i := i+2) (loop (fun _ => true) streamBody)
      (stream e xs :: stream e ys :: s) ([]::stream e (xs.reverse++ys)::s)
      (18*(stream e xs).length+1) := by
    induction xs generalizing ys with
    | nil => exact .done
    | cons a xs ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,stream_cons,length_pair]
      obtain ⟨b,r,he⟩ := nonempty_pair (e a) (stream e xs)
      have hb := separate_runs (i := i+1) (s := stream e ys :: s) (e a) (stream e xs)
      rw [he] at hb ⊢
      exact (Runs.again (b := b) rfl
        (Runs.push.seq (hb.seq (Runs.swap.seq ((join_runs _ _).under _))))
        (ih (a::ys))).mono (by omega)
  have hs := h []
  rw [List.append_nil] at hs
  exact (insert_runs.seq (hs.seq .free)).mono (by omega)

end Cmd

namespace Build
variable {n : A → ℕ} {u v : A → Word}

theorem binary (h : Build n u v) : Build n u (fun a => Stack.binary (v a)) :=
  h.outputOp packBits (c := 8) (fun _ => (packBits_runs _).mono (by omega))

theorem unbinary (h : Build n u (fun a => Stack.binary (v a))) : Build n u v :=
  h.outputOp unpackBits (c := 8) (fun a => (unpackBits_runs _).mono (by
    have ht : (v a).length ≤ (Stack.binary (v a)).length := stream_length _ _
    omega))

end Build
end PlanarHgas.Stack
