import PlanarHgas.CHLogic
import PlanarHgas.CHHierarchy

/-! A succinct input need only expose its binary length and an indexed
reader, both of polynomial cost. A formula with fixed syntax on such
an input gives a finite nesting of polynomial-time counting tests. -/

namespace PlanarHgas.CHR

open BitWords FixedField BitModel Circuits.FO Slp.Emit

def padded (w : Word) : Word :=
  (readProgram w).elim [] (fun p => table p.2)

theorem posSLP_iff (w : Word) : posSLP w ↔ accepts (padded w) := by
  unfold padded posSLP
  cases h : readProgram w with
  | none =>
    simp only [Option.elim_none,reduceCtorEq,false_and,exists_false,accepts,List.length_nil]
    rw [false_iff]
    intro h'
    obtain ⟨N,hN,hN',_⟩ := h'
    have : 0 < radix N ^ 4 := by unfold radix; positivity
    omega
  | some p => simp [accepts_table]

variable {A B : Type} [Width B] {Γ : Context A} {r : B → A}

structure Succinct (Γ : Context A) (r : B → A) : Prop where
  read : FP (fun a : B × ℕ => bitAt (Γ.input (r a.1)) a.2)
  variable_fp : ∀ f ∈ Γ.vars, FP (fun a => f (r a))

theorem Succinct.up (h : Succinct Γ r) :
    Succinct Γ.up (fun a : B × ℕ => (r a.1,a.2)) := by
  refine ⟨h.read.comp (FP.id.fst.fst.pair FP.id.snd),?_⟩
  rintro _ (⟨f,rfl⟩|he)
  · exact (h.variable_fp _ f.property).comp FP.id.fst
  · rw [Set.mem_singleton_iff.mp he]
    exact FP.id.snd

theorem Succinct.term (h : Succinct Γ r) {f : A → ℕ} (hf : Term Γ f) :
    FP (fun a => f (r a)) := by
  induction hf with
  | var hg => exact h.variable_fp _ hg
  | const n => exact .const n
  | add _ _ ih ik => exact ih.nadd ik
  | mul _ _ ih ik => exact ih.nmul ik

theorem Succinct.translate [HasFuel B] (h : Succinct Γ r) {p : A → Prop}
    (hp : Form majority Γ p) : CH (fun a => p (r a)) := by
  induction hp generalizing B with
  | eq hf hg => exact CH.eq (h.term hf) (h.term hg)
  | lt hf hg => exact CH.lt (h.term hf) (h.term hg)
  | @bit A Γ f g hf hg =>
    have hu := ((FP.natWord.comp (h.term hf)).getElem? (h.term hg)).getD (.const false)
    apply (CH.leaf hu).congr
    intro a
    change bitAt (natWord (f (r a))) (g (r a)) = true ↔ _
    rw [Serial.magnitude_bit,magnitude_natWord]
  | read hf => exact CH.leaf (h.read.comp (FP.id.pair (h.term hf)))
  | not _ ih => exact (ih h).not
  | and _ _ ih ik => exact (ih h).and (ik h)
  | @ex A Γ f p hf _ ih =>
    exact CH.exists_le (p := fun a i => p (r a) i) (h.term hf) (ih h.up)
  | @oracle A Γ w hw _ ih =>
    exact CH.word_majority (w := fun a => w (r a)) (h.term hw) (ih h.up)

theorem succinct_CH [HasFuel B] {w : B → Word} {L : Word → Prop}
    (hd : Decides majority L) (hl : FP (fun a => (w a).length))
    (hr : FP (fun a : B × ℕ => bitAt (w a.1) a.2)) : CH (fun a => L (w a)) := by
  have h : Succinct root w := by
    refine ⟨hr,?_⟩
    rintro _ (rfl : _ = List.length)
    exact hl
  exact h.translate (Bare.form (root_tuples_iff.mp (decides_iff.mp hd)))

theorem posSLP_of_reader (hl : FP (fun w => (padded w).length))
    (hr : FP (fun a : Word × ℕ => bitAt (padded a.1) a.2)) : CH posSLP :=
  (succinct_CH (w := padded) decoder_uniform hl hr).congr (fun w => (posSLP_iff w).symm)

end PlanarHgas.CHR
