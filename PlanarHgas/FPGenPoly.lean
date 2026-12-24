import PlanarHgas.FPGenShape

/-! Evaluate the numerator polynomial in the companion matrix. -/
namespace PlanarHgas.BitModel.Builder
open Slp

abbrev PolyData := Shape × Mat × List ℕ × Clock × Clock × List ℤ

def polynomial (o : Shape) (r : Mat) (ks : List ℕ) (dim τ : Clock)
    (a : List ℤ) : Gen Mat :=
  tab o.2 fun ij => summation ks fun i => do
    let z ← integer τ (read a i)
    let p ← power o r (dim.take i)
    emit .mul z (get ij p)

theorem power_of {A : Type} [Width A] [Frame A]
    {o : A → Shape} {r : A → Mat} {k : A → Clock} (ho : Safe o) (hr : Safe r) (hk : Safe k) :
    Build (fun x => power (o x) (r x) (k x)) := by
  have h := power_build.comp (ho.pair (hr.pair hk))
  dsimp only at h
  exact h

theorem polynomial_build : Build (fun t : PolyData =>
    polynomial t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) := by
  unfold polynomial
  apply tab_build
  · safe_gen
  apply sum_build
  · safe_gen
  apply Build.seq
  · apply int_build
    · safe_gen
    apply Safe.read <;> safe_gen
  apply Build.seq
  · apply power_of
    · safe_gen
    · safe_gen
    apply Safe.take <;> safe_gen
  apply emit_build <;> safe_gen

theorem send_polynomial {n : ℕ} {R : Emit.Wires (Emit.Index n)} {r : Mat}
    (hr : Agrees slot R r) (dim τ : Clock) (a : List ℤ) :
    Sends (Emit.poly (Emit.order n) R dim.length τ.length (read a))
      (polynomial (shape n) r (indices dim.length) dim τ a) (Agrees slot) := by
  unfold Emit.poly polynomial
  apply send_table slot_inj
  intro ij
  apply send_sum Fin.val
  intro i
  apply (send_integer τ _).bind
  rintro z _ rfl
  have h := send_power hr (dim.take i.val)
  rw [List.length_take,min_eq_left i.isLt.le] at h
  apply h.bind
  intro P p hp
  exact send_read .mul rfl (hp ij)

end PlanarHgas.BitModel.Builder
