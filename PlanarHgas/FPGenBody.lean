import PlanarHgas.FPGenCompanion
import PlanarHgas.FPGenPoly

/-! Assemble the Newton approximation. The final copy into the output
register is part of the emitted tape. -/
namespace PlanarHgas.BitModel.Builder
open Slp
open private body from PlanarHgas.EmitApprox

abbrev Request := Shape × (ℕ × Clock × List ℤ) × (List ℕ × Clock × Clock × List ℤ) × Clock × Slot

def request (dim τ τ₁ k : Clock) (d a : List ℤ) : Request :=
  (shape dim.length,(dim.length,τ,d),(indices dim.length,dim,τ₁,a),k,
   ((1,dim.length-1),(0,0)))

def iterate (o : Shape) (r : Mat) (k : Clock) : Gen Mat := do
  let m ← seed o r
  newton o m k

def generate (x : Request) : Gen ℕ := do
  let r ← companion x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2
  let y ← iterate x.1 r x.2.2.2.1
  let p ← polynomial x.1 r x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2.1 x.2.2.1.2.2.2
  let i ← identity x.1
  let h ← average x.1 i y
  let m ← product x.1 p h
  let l ← integer x.2.1.2.1 (read x.2.1.2.2 x.2.1.1)
  emit .div (get x.2.2.2.2 m) l

def finish (x : Request) : Gen ℕ := do
  let i ← generate x
  emit .mul i 0

variable {A : Type} [Width A] [Frame A] {o : A → Shape} {r v : A → Mat}

private theorem iterate_of {k : A → Clock} (ho : Safe o) (hr : Safe r) (hk : Safe k) :
    Build (fun x => iterate (o x) (r x) (k x)) := by
  have h := seed_build.comp (ho.pair hr)
  dsimp only at h
  unfold iterate
  apply Build.seq h
  have h' := newton_build.comp
    ((ho.comp Safe.id.fst).pair (Safe.id.snd.pair (hk.comp Safe.id.fst)) :
      Safe (fun t : A × Mat => (o t.1,t.2,k t.1)))
  dsimp only at h' ⊢
  exact h'

private theorem polynomial_of {z : A → List ℕ} {i b : A → Clock} {a : A → List ℤ}
    (ho : Safe o) (hr : Safe r) (hz : Safe z) (hi : Safe i) (hb : Safe b) (ha : Safe a) :
    Build (fun x => polynomial (o x) (r x) (z x) (i x) (b x) (a x)) := by
  have h := polynomial_build.comp (ho.pair (hr.pair (hz.pair (hi.pair (hb.pair ha)))))
  dsimp only at h
  exact h

private theorem product_of (ho : Safe o) (hr : Safe r) (hv : Safe v) :
    Build (fun x => product (o x) (r x) (v x)) := by
  have h := product_build.comp (ho.pair (hr.pair hv))
  dsimp only at h
  exact h

private theorem average_of (ho : Safe o) (hr : Safe r) (hv : Safe v) :
    Build (fun x => average (o x) (r x) (v x)) := by
  have h := average_build.comp (ho.pair (hr.pair hv))
  dsimp only at h
  exact h

theorem generate_build : Build generate := by
  change Build (fun x => generate x)
  unfold generate
  apply Build.seq
  · have h := companion_build.comp (show Safe (fun x : Request => (x.1,x.2.1)) by safe_gen)
    dsimp only at h
    exact h
  apply Build.seq
  · apply iterate_of <;> safe_gen
  apply Build.seq
  · apply polynomial_of <;> safe_gen
  apply Build.seq
  · exact identity_build.comp Safe.id.fst.fst.fst.fst
  apply Build.seq
  · apply average_of <;> safe_gen
  apply Build.seq
  · apply product_of <;> safe_gen
  apply Build.seq
  · apply int_build
    · safe_gen
    apply Safe.read <;> safe_gen
  apply emit_build <;> safe_gen

theorem finish_build : Build finish := by
  change Build (fun x => finish x)
  unfold finish
  apply Build.seq generate_build
  exact emit_build _ Safe.id.snd Safe.zero

theorem send_iterate {n : ℕ} {R : Emit.Wires (Emit.Index n)} {r : Mat}
    (hr : Agrees slot R r) (k : Clock) :
    Sends (Emit.iterate n R k.length) (iterate (shape n) r k) (Agrees slot) := by
  unfold Emit.iterate iterate
  apply (send_seed hr).bind
  intro M m hm
  exact send_newton hm k

theorem send_generate (dim τ τ₁ k : Clock) (d a : List ℤ) (hn : 0 < dim.length) :
    Sends (body hn τ.length τ₁.length k.length (read d) (read a))
      (generate (request dim τ τ₁ k d a)) Eq := by
  unfold body generate
  dsimp only [request]
  apply (send_companion dim.length τ d).bind
  intro R r hr
  apply (send_iterate hr k).bind
  intro Y y hy
  apply (send_polynomial hr dim τ₁ a).bind
  intro P p hp
  apply (send_identity dim.length).bind
  intro I i hi
  apply (send_average hi hy).bind
  intro H h hh
  apply (send_product hp hh).bind
  intro M m hm
  apply (send_integer τ _).bind
  rintro l _ rfl
  exact send_read .div (hm ((1,⟨dim.length-1,by omega⟩),(0,⟨0,hn⟩))) rfl

def completed (x : Request) : Tape := (finish x []).2

theorem completed_fp : FP completed :=
  (finish_build.fp.comp (FP.id.pair (.const []))).snd

theorem completed_eq (dim τ τ₁ k : Clock) (d a : List ℤ) (hn : 0 < dim.length) :
    completed (request dim τ τ₁ k d a) =
    tape (Emit.approximation dim.length τ.length τ₁.length k.length (read d) (read a)) := by
  rw [Emit.approximation,dif_pos hn]
  have h := (send_generate dim τ τ₁ k d a hn).bind
    (c := fun i => Emit.gate .mul i 0) (d := fun i => emit .mul i 0)
    (T := Eq) (fun _ _ he => send_read .mul he rfl)
  exact (h Emit.start).2.symm

end PlanarHgas.BitModel.Builder
