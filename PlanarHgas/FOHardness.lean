import PlanarHgas.FOShifted
import PlanarHgas.ShiftedDynamics
import PlanarHgas.MajorityProjection

/-! A single fixed formula describes the whole family. Substitution
applies at each occurrence of a majority gate, including gates whose
ordered ports are specified by another oracle formula. -/

namespace PlanarHgas.Circuits.FO

open BitWords FixedField

variable {A : Type} {Γ : Context A} {O : Language} {d : ℕ}

def Uniform (O L : Language) : Prop := Form O root L

def UniformHard (O : Language) : Prop := ∀ L, Uniform majority L → Uniform O L

def Implements (O : Language) : Prop :=
  ∀ {A : Type} {Γ : Context A} {w : A → Word}, Source O Γ w →
    Form O Γ (fun a => majority (w a))

theorem Form.substitute {P : A → Prop} (s : Implements O) (h : Form majority Γ P) :
    Form O Γ P := by
  induction h with
  | eq h k => exact .eq h k
  | lt h k => exact .lt h k
  | bit h k => exact .bit h k
  | read h => exact .read h
  | not _ ih => exact ih.not
  | and _ _ ih ik => exact ih.and ik
  | ex h _ ih => exact .ex h ih
  | oracle h _ ih => exact s ⟨h,ih⟩

theorem Implements.hard (s : Implements O) : UniformHard O :=
  fun _ h => Form.substitute s h

private def resize (w : Word) (m : ℕ) := List.ofFn (fun i : Fin m => bitAt w i.val)

/-- Bind the exact length before invoking the oracle. No padding
invariance of the oracle language is needed. -/
theorem Form.oracle_length {f : A → Word} {b : A → ℕ} (hb : Term Γ b)
    (hbound : ∀ a, (f a).length ≤ b a)
    (hlen : Form O Γ.up (fun ai => ai.2 = (f ai.1).length))
    (hbits : Form O Γ.up (fun ai => bitAt (f ai.1) ai.2 = true)) :
    Form O Γ (fun a => O (f a)) := by
  let v := fun a : A × ℕ => resize (f a.1) a.2
  have hvlen : Term Γ.up (fun a => (v a).length) := by
    simpa [v,resize] using (Term.snd (Γ := Γ))
  have hvbits : Form O Γ.up.up (fun a => bitAt (v a.1) a.2 = true) := by
    apply ((Form.lt Term.snd Term.snd.fst).and (hbits.rename (Rename.fst Γ).up)).congr
    rintro ⟨⟨a,i⟩,j⟩
    by_cases h : j < i <;> simp [v,resize,bitAt,h]
  have h := Form.ex (p := fun a i => i = (f a).length ∧ O (v (a,i))) hb
    (hlen.and (Form.oracle (w := v) hvlen hvbits))
  apply h.congr
  intro a
  simp [v,resize,input_word,hbound]

theorem implements_gas (hd : Odd d) : Implements (hgas d) := by
  intro A Γ w hw
  exact (Form.oracle_length (f := fun a => project d (w a))
    (((pad_bound_def hw.length 128).add (.const 1)).mul (.const (4*(d+1))))
    (fun _ => project_length_le d _)
    ((gas_length_def d hw.length.fst .snd).congr (fun _ => Position.output_length d _ _))
    (gas_bit_def d hw.fst .snd)).congr (fun _ => project_spec hd _)

theorem implements_shifted (mode : Bool) (d : ℕ)
    (hs : ∀ w, O (Shifted.output mode d w) ↔ ¬majority w) : Implements O := by
  intro A Γ w hw
  exact (Form.oracle_length (f := fun a => Shifted.output mode d (w a))
    (((pad_bound_def hw.length 16384).add (.const 1)).mul (.const (4*(d+1))))
    (fun _ => Shifted.output_length_le mode d _)
    ((shifted_length_def d hw.length.fst .snd).congr
      (fun _ => Shifted.lengthRule_iff mode d _ _))
    (shifted_bit_def mode d hw.fst .snd)).not.congr (fun _ => (not_congr (hs _)).trans not_not)

theorem gas_uniform_hard (hd : Odd d) : UniformHard (hgas d) := Implements.hard (implements_gas hd)

theorem hls_uniform_hard (hd : 0 < d) : UniformHard (hls d) :=
  Implements.hard (implements_shifted false d (Shifted.output_hls hd))

theorem centre_uniform_hard (hd : Odd d) : UniformHard (centre d) :=
  Implements.hard (implements_shifted true d (Shifted.output_centre hd))

end PlanarHgas.Circuits.FO
