import PlanarHgas.BitReductions
import PlanarHgas.EmitHermite
import PlanarHgas.RayAlgorithm

/-! Executable rotating branch for Lyapunov stability and centres. -/
namespace PlanarHgas.BitWords
open DenseRat GasInput Slp Slp.Emit

noncomputable def fieldOf (h : FieldData) :=
  field (dense h.1 (realCoeffs h.2.1)) (dense h.1 (realCoeffs h.2.2))

def hls (w : Word) : Prop := ∃ h, readField w = some h ∧ Lyapunov (fieldOf h)
def centre (w : Word) : Prop := ∃ h, readField w = some h ∧ Centre (fieldOf h)

def rotation (h : FieldData) : Option (List ℤ × List ℤ) :=
  if Odd h.1 then
    if hasRay h.2.1 h.2.2 then none else some (rotatingPair h.2.1 h.2.2)
  else none

def HasDirection (h : FieldData) : Prop :=
  ∃ θ, angular (dense h.1 (realCoeffs h.2.1)) (dense h.1 (realCoeffs h.2.2)) θ = 0

theorem rotation_none (h : FieldData) : rotation h = none ↔ HasDirection h := by
  obtain ⟨n,a,b⟩ := h
  by_cases ho : Odd n
  · simp only [rotation,ho,if_true,HasDirection]
    rw [← hasRay_iff_angular]
    cases hasRay a b <;> simp
  · have hd := dense_even_ray (n.even_or_odd.resolve_right ho) (realCoeffs a) (realCoeffs b)
    simp only [rotation,ho,if_false,HasDirection]
    exact iff_of_true trivial hd

theorem rotation_some {h : FieldData} {p : List ℤ × List ℤ} (hr : rotation h = some p) :
    (pair p).valid ∧ (Lyapunov (fieldOf h) ↔ 0 ≤ (pair p).value) ∧
      (Centre (fieldOf h) ↔ (pair p).value = 0) := by
  obtain ⟨n,a,b⟩ := h
  simp only [rotation] at hr
  split at hr
  · rename_i ho
    split at hr
    · contradiction
    · rename_i hn
      cases Option.some.inj hr
      obtain ⟨hv,hd,he,_⟩ := rotating_spec a b ho hn
      cases n with
      | zero => simp at ho
      | succ n =>
        exact ⟨hv,(rotating_tests (dense_homogeneous _ _) (dense_homogeneous _ _)
          (dense_smooth _ _) (dense_smooth _ _) hd he).2⟩
  · contradiction

theorem no_centre_of_none {h : FieldData} (hn : 0 < h.1) (hr : rotation h = none) :
    ¬ Centre (fieldOf h) := by
  intro hc
  obtain ⟨θ,hθ⟩ := (rotation_none h).mp hr
  exact ((dense_centre_iff hn _ _).mp hc).1 θ hθ

/-- Complement a well-formed integer program by appending 1 - output. -/
def nonpositive {n : ℕ} (p : Program n) := p.step .sub 0 (Fin.last n)

theorem nonpositive_spec {n : ℕ} (p : Program n) :
    (nonpositive p).positive ↔ ¬p.positive := by
  rw [nonpositive,Program.positive,Program.output,Program.val_new,Program.val_zero,
    Program.positive,Program.output]
  change 0 < 1 - p.val _ ↔ _
  omega

def weakProgram (a d : List ℤ) : Word :=
  programBits (nonpositive (hermiteQuery d a (-1)).2)

theorem weakProgram_spec {a d : List ℤ} (hv : (pair (a,d)).valid) :
    0 ≤ (pair (a,d)).value ↔ posSLP (weakProgram a d) := by
  have h := (hermiteQuery_spec (a := a) (d := d) (σ := -1) hv (Or.inr rfl)).2
  rw [weakProgram,posSLP_programBits,nonpositive_spec,← h]
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,neg_pos,not_lt]
  rfl

def stabilityProgram (h : FieldData) : Word :=
  match rotation h with
  | some (a,d) => weakProgram a d
  | none => if raysStable h.2.1 h.2.2 then programBits Program.one else zeroProgram

theorem stabilityProgram_spec {h : FieldData} (hn : 0 < h.1) :
    Lyapunov (fieldOf h) ↔ posSLP (stabilityProgram h) := by
  cases hr : rotation h with
  | none =>
    have ha := (hasRay_iff_angular h.2.1 h.2.2).mpr ((rotation_none h).mp hr)
    rw [fieldOf,← raysStable_spec _ _ hn ha,stabilityProgram,hr]
    dsimp only
    split
    · rw [posSLP_programBits]
      exact iff_of_true (by assumption) (by change (0:ℤ) < 1; decide)
    · exact iff_of_false (by assumption) zeroProgram_reject
  | some p =>
    obtain ⟨a,d⟩ := p
    obtain ⟨hv,hl,_⟩ := rotation_some hr
    rw [stabilityProgram,hr,hl]
    exact weakProgram_spec hv

def hlsToProgram (w : Word) : Word :=
  match readField w with
  | none => zeroProgram
  | some h => stabilityProgram h

theorem hlsToProgram_spec (w : Word) : hls w ↔ posSLP (hlsToProgram w) := by
  cases he : readField w with
  | none => simp [hls,hlsToProgram,he,zeroProgram_reject]
  | some h =>
    simp only [hls,hlsToProgram,he,Option.some.injEq,exists_eq_left']
    exact stabilityProgram_spec (readField_size he).1

end PlanarHgas.BitWords
