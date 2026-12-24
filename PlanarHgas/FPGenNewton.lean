import PlanarHgas.FPGenInverse

/-! Iteration on unary clocks, with a single shared matrix per step. -/
namespace PlanarHgas.BitModel.Builder
open Slp

def next (o : Shape) (r : Mat) : Gen Mat := do
  let v ← inverse o r
  average o r v

def newton (o : Shape) (r : Mat) (k : Clock) := scan (fun _ => next o) r k

def power (o : Shape) (r : Mat) (k : Clock) : Gen Mat := do
  let i ← identity o
  scan (fun _ a => product o a r) i k

theorem next_build : Build (fun t : Shape × Mat => next t.1 t.2) := by
  unfold next
  apply Build.seq inverse_build
  have h := average_build.comp
    (Safe.id.fst.fst.pair (Safe.id.fst.snd.pair Safe.id.snd) :
      Safe (fun t : (Shape × Mat) × Mat => (t.1.1,t.1.2,t.2)))
  dsimp only at h ⊢
  exact h

theorem newton_build : Build (fun t : Shape × Mat × Clock => newton t.1 t.2.1 t.2.2) := by
  unfold newton
  apply scan_build
  · safe_gen
  · safe_gen
  have h := next_build.comp (Safe.id.fst.fst.pair Safe.id.snd.snd :
    Safe (fun t : (Shape × Mat × Clock) × Unit × Mat => (t.1.1,t.2.2)))
  dsimp only at h ⊢
  exact h

theorem power_build : Build (fun t : Shape × Mat × Clock => power t.1 t.2.1 t.2.2) := by
  unfold power
  apply Build.seq (identity_build.comp Safe.id.fst)
  apply scan_build
  · safe_gen
  · safe_gen
  have h := product_build.comp
    (show Safe (fun t : ((Shape × Mat × Clock) × Mat) × Unit × Mat =>
      (t.1.1.1,t.2.2,t.1.1.2.1)) by safe_gen)
  dsimp only at h ⊢
  exact h

variable {n : ℕ} {R : Emit.Wires (Emit.Index n)} {r : Mat}

theorem send_newton (hr : Agrees slot R r) (k : Clock) :
    Sends (Emit.newton (Emit.order n) R k.length) (newton (shape n) r k) (Agrees slot) := by
  unfold newton
  induction k with
  | nil => exact Sends.pure hr
  | cons x xs ih =>
    rw [List.length_cons,Emit.newton,scan]
    apply ih.bind
    intro W w hw
    unfold next
    apply (send_inverse hw).bind
    intro V v hv
    exact send_average hw hv

theorem send_power (hr : Agrees slot R r) (k : Clock) :
    Sends (Emit.power (Emit.order n) R k.length) (power (shape n) r k) (Agrees slot) := by
  unfold power
  induction k with
  | nil =>
    simp only [scan,bind_pure,Emit.power]
    exact send_identity _
  | cons x xs ih =>
    rw [List.length_cons,Emit.power]
    simp only [scan]
    rw [← bind_assoc]
    apply ih.bind
    intro W w hw
    exact send_product hw hr

end PlanarHgas.BitModel.Builder
