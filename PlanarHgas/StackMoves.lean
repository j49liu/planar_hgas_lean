import PlanarHgas.StackMachine

/-! Stack macros for one-bit transfers, copying and framed pairs. -/
namespace PlanarHgas.Stack.Cmd
open BitWords
variable {i : ℕ} {s : List Word}

def emit : Word → Cmd (i+1) (i+1)
  | [] => skip
  | b::w => (emit w).seq (push b)

theorem emit_runs (v w : Word) :
    Runs (i := i+1) (emit v) (w::s) ((v++w)::s) v.length := by
  induction v with
  | nil => exact .skip
  | cons b v ih => exact ih.seq .push

def erase : Cmd (i+1) i := (loop (fun _ => true) (fun _ => skip)).seq free

theorem erase_runs (v : Word) : Runs (j := i) erase (v::s) s (v.length+2) := by
  have h : Runs (i := i+1) (loop (fun _ => true) (fun _ => skip)) (v::s) ([]::s)
      (v.length + 1) := by
    induction v with
    | nil => exact .done
    | cons b v ih =>
      simpa only [Nat.zero_add,List.length_cons] using Runs.again (b := b) rfl .skip ih
  exact h.seq .free

def insert : Cmd (i+1) (i+2) := new.seq swap

theorem insert_runs {v : Word} : Runs (i := i+1) insert (v::s) (v::[]::s) 2 :=
  Runs.new.seq .swap

def transfer (f : Bool → Word) : Cmd (i+2) (i+1) :=
  (loop (fun _ => true) (fun b => (emit (f b)).under)).seq free

theorem transfer_runs (v w : Word) (f : Bool → Word) (k : ℕ) (hk : ∀ b, (f b).length ≤ k) :
    Runs (j := i+1) (transfer f) (v::w::s) ((v.reverse.flatMap f ++ w)::s)
      ((k+1)*v.length+2) := by
  suffices h : Runs (i := i+2) (loop (fun _ => true) (fun b => (emit (f b)).under))
      (v::w::s) ([]::(v.reverse.flatMap f ++ w)::s) ((k+1)*v.length+1) from h.seq .free
  induction v generalizing w with
  | nil => simpa using (Runs.done (i := i+1) (x := w::s) (c := fun _ => true)
        (f := fun b => (emit (f b)).under))
  | cons b v ih =>
    simp only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc,List.length_cons,Nat.mul_add,Nat.mul_one]
    exact (Runs.again (b := b) rfl ((emit_runs (f b) w).under v)
      (ih (f b ++ w))).mono (by have := hk b; omega)

def rev : Cmd (i+1) (i+1) := insert.seq (transfer (fun b => [b]))

theorem rev_runs (v : Word) : Runs (i := i+1) rev (v::s) (v.reverse::s) (2*v.length+4) := by
  have h := (insert_runs (i := i) (s := s)).seq
    (transfer_runs v [] (fun b => [b]) 1 (fun _ => le_rfl))
  simp at h
  exact h.mono (by omega)

def append : Cmd (i+2) (i+1) := rev.seq (transfer (fun b => [b]))

theorem append_runs (v w : Word) :
    Runs (j := i+1) append (v::w::s) ((v++w)::s) (4*v.length+6) := by
  have h := (rev_runs (i := i+1) (s := w::s) v).seq
    (transfer_runs v.reverse w (fun b => [b]) 1 (fun _ => le_rfl))
  simp at h
  exact h.mono (by omega)

def join : Cmd (i+2) (i+1) :=
  rev.seq ((push false).under.seq (transfer (fun b => [true,b])))

theorem frame_flat (v : Word) :
    frame v = v.flatMap (fun b => [true,b]) ++ [false] := by
  induction v <;> simp [frame, *]

theorem join_runs (v w : Word) :
    Runs (j := i+1) join (v::w::s) (pair v w :: s) (5*v.length+7) := by
  have h := (rev_runs (i := i+1) (s := w::s) v).seq ((Runs.push.under _).seq
    (transfer_runs v.reverse (false::w) (fun b => [true,b]) 2 (fun _ => le_rfl)))
  simp only [List.reverse_reverse,List.length_reverse] at h
  simp only [pair,frame_flat,List.append_assoc,List.singleton_append]
  exact h.mono (by omega)

def separate : Cmd (i+1) (i+2) :=
  insert.seq ((loop id (fun _ => pop skip (fun b => (push b).under))).seq (swap.seq rev))

theorem separate_runs (v w : Word) :
    Runs (i := i+1) separate (pair v w :: s) (v::w::s) (5*v.length+8) := by
  have h (a : Word) : Runs (i := i+2)
      (loop id (fun _ => pop skip (fun b => (push b).under))) (pair v w :: a :: s)
      (w :: (v.reverse++a) :: s) (3*v.length+1) := by
    induction v generalizing a with
    | nil => exact .stop rfl
    | cons b v ih =>
      change Runs _ ((true::b::pair v w)::a::s) _ _
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        Nat.mul_add,Nat.mul_one]
      exact (Runs.again (b := true) rfl (Runs.bit (b := b) (Runs.push.under _)) (ih (b::a))).mono (by omega)
  have hs := h []
  rw [List.append_nil] at hs
  have ht := insert_runs.seq (hs.seq (Runs.swap.seq (rev_runs _)))
  rw [List.reverse_reverse,List.length_reverse] at ht
  exact ht.mono (by omega)

def dup : Cmd (i+1) (i+2) :=
  insert.seq (insert.seq
    ((loop (fun _ => true) (fun b => ((push b).seq (push b).under).under)).seq
      (free.seq (rev.seq rev.under))))

theorem dup_runs (v : Word) : Runs (i := i+1) dup (v::s) (v::v::s) (7*v.length+14) := by
  have h (a : Word) : Runs (i := i+3) (loop (fun _ => true)
      (fun b => ((push b).seq (push b).under).under))
      (v::a::a::s) ([]::(v.reverse++a)::(v.reverse++a)::s) (3*v.length+1) := by
    induction v generalizing a with
    | nil => exact .done
    | cons b v ih =>
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        Nat.mul_add,Nat.mul_one]
      exact (Runs.again (b := b) rfl ((Runs.push.seq (Runs.push.under _)).under _)
        (ih (b::a))).mono (by omega)
  have hs := h []
  rw [List.append_nil] at hs
  have ht := insert_runs.seq (insert_runs.seq (hs.seq
    (Runs.free.seq ((rev_runs _).seq ((rev_runs _).under _)))))
  simp only [List.reverse_reverse,List.length_reverse] at ht
  exact ht.mono (by omega)

end PlanarHgas.Stack.Cmd
