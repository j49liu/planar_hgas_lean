import PlanarHgas.FPGenTable

/-! Exact simulation by the table and sum loops. -/
namespace PlanarHgas.BitModel.Builder
open Slp

variable {I B : Type}

theorem tab_cons (b : B) (bs : List B) (f : B → Gen ℕ) :
    tab (b::bs) f = (do
      let w ← tab bs f
      let v ← f b
      pure ((b,v)::w)) := by
  funext s
  rw [tab,pass]
  rfl

theorem sum_cons (b : B) (bs : List B) (f : B → Gen ℕ) :
    summation (b::bs) f = (do
      let w ← summation bs f
      let v ← f b
      emit .add v w) := by
  funext s
  rfl

theorem send_sum {xs : List I} (k : I → B) {f : I → Emit.Gen ℕ} {g : B → Gen ℕ}
    (h : ∀ i, Sends (f i) (g (k i)) Eq) :
    Sends (Emit.sum xs f) (summation (xs.map k) g) Eq := by
  induction xs with
  | nil => exact send_zero
  | cons i js ih =>
    rw [Emit.sum,List.map_cons,sum_cons]
    apply ih.bind
    rintro w _ rfl
    apply (h i).bind
    rintro v _ rfl
    exact send_emit _ _ _

variable [DecidableEq B]

def Agrees (k : I → B) (f : I → ℕ) (d : Dict B) := ∀ i, f i = get (k i) d

variable [DecidableEq I]

theorem Agrees.cons {k : I → B} (hk : Function.Injective k) {f : I → ℕ} {d : Dict B}
    (h : Agrees k f d) (i : I) (v : ℕ) :
    Agrees k (Function.update f i v) ((k i,v)::d) := by
  intro j
  by_cases he : j = i
  · subst j; simp [get]
  rw [Function.update_of_ne he,get,if_neg (fun e => he (hk e.symm)),h]

theorem send_table {xs : List I} {k : I → B} (hk : Function.Injective k)
    {f : I → Emit.Gen ℕ} {g : B → Gen ℕ}
    (h : ∀ i, Sends (f i) (g (k i)) Eq) :
    Sends (Emit.table xs f) (tab (xs.map k) g) (Agrees k) := by
  induction xs with
  | nil => exact fun _ => ⟨fun _ => rfl,rfl⟩
  | cons i js ih =>
    rw [Emit.table,List.map_cons,tab_cons]
    apply ih.bind
    intro a d h'
    apply (h i).bind
    rintro v _ rfl
    exact Sends.pure (h'.cons hk i v)

theorem send_read {i j i' j' : ℕ} (op : RatOp)
    (h : i = i') (h' : j = j') :
    Sends (Emit.gate op i j) (emit op i' j') Eq := by subst i' j'; exact send_emit _ _ _

end PlanarHgas.BitModel.Builder
