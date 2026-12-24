import PlanarHgas.FOMultiply

/-! Elimination of arithmetic terms. The exact length tests, source
selection tests and substitution theorems now hold with only order,
BIT, constants, equality and the external word and oracle predicates. -/

namespace PlanarHgas.Circuits.FO

open BitWords FixedField

variable {A : Type} {Γ : Context A} {O L : Language}
  {f : A → ℕ} {p : A → Prop} {d : ℕ}

theorem Term.value (h : Term Γ f) : Value O Γ f := by
  induction h with
  | var h => exact .name (.var h)
  | const n => exact .const n
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

private theorem oracle_value {v : A → Word} (h : Value O Γ (fun a => (v a).length))
    (k : Bare O Γ.up (fun a => bitAt (v a.1) a.2 = true)) :
    Bare O Γ (fun a => O (v a)) := by
  let w (a : A × ℕ) := List.ofFn (fun j : Fin a.2 => bitAt (v a.1) j.val)
  have hw : Name Γ.up (fun a => (w a).length) := by
    simpa [w] using (Name.snd (Γ := Γ))
  have ht : Bare O Γ.up.up (fun a => bitAt (w a.1) a.2 = true) := by
    apply ((Bare.lt Name.snd Name.snd.fst).and (k.ren (Ren.fst Γ).up)).congr
    rintro ⟨⟨a,i⟩,j⟩
    by_cases h : j < i <;> simp [w,bitAt,h]
  exact (h.bind (P := fun a i => O (w (a,i))) (Bare.oracle (w := w) hw ht)).congr
    (fun a => by simp [w,input_word])

theorem Form.bare (h : Form O Γ p) : Bare O Γ p := by
  induction h with
  | eq h k => exact h.value.eq k.value
  | lt h k => exact h.value.lt k.value
  | bit h k => exact h.value.bit k.value
  | @read A Γ f h =>
    exact h.value.bind (P := fun a i => bitAt (Γ.input a) i = true) (.read .snd)
  | not _ ih => exact ih.not
  | and _ _ ih ik => exact ih.and ik
  | ex h _ ih => exact h.value.ex ih
  | oracle h _ ih => exact oracle_value h.value ih

theorem bare_iff : Bare O Γ p ↔ Form O Γ p := ⟨Bare.form,Form.bare⟩

/-- Literal formulas for the lengths of the fields and for selecting
a constant one or a designated source. The two index variables j,i
are the output and input positions respectively. -/
theorem gas_selection (d : ℕ) (O : Language) :
    Bare O root.up (fun wj => wj.2 = (project d wj.1).length) ∧
    Bare O root.up (fun wj => Position.mark d wj.1.length wj.2 none) ∧
    Bare O root.up.up (fun wi => Position.mark d wi.1.1.length wi.1.2 (some wi.2)) := by
  have hn : Term root List.length := .var rfl
  exact ⟨((gas_length_def d hn.fst .snd).congr
      (fun _ => Position.output_length d _ _)).bare,
    (gas_mark_def d hn.fst .snd (Or.inl (fun _ => rfl))).bare,
    (gas_mark_def d hn.fst.fst Term.snd.fst (Or.inr ⟨_,.snd,fun _ => rfl⟩)).bare⟩

theorem shifted_selection (mode : Bool) (d : ℕ) (O : Language) :
    Bare O root.up (fun wj => wj.2 = (Shifted.output mode d wj.1).length) ∧
    Bare O root.up (fun wj => bitAt (Shifted.output mode d wj.1) wj.2 = true) := by
  have hw : Source O root id := ⟨.var rfl,.read .snd⟩
  exact ⟨((shifted_length_def d hw.length.fst .snd).congr
    (fun _ => Shifted.lengthRule_iff mode d _ _)).bare,
    (shifted_bit_def mode d hw.fst .snd).bare⟩

def BITUniform (O L : Language) : Prop := Bare O root L

def BITHard (O : Language) : Prop := ∀ L, BITUniform majority L → BITUniform O L

theorem BITUniform.computes (h : BITUniform O L) : OracleAC0 O L :=
  Uniform.computes (Bare.form h)

theorem UniformHard.bit (h : UniformHard O) : BITHard O :=
  fun L hL => Form.bare (h L (Bare.form hL))

theorem gas_bit_hard (hd : Odd d) : BITHard (hgas d) := (gas_uniform_hard hd).bit

theorem hls_bit_hard (hd : 0 < d) : BITHard (hls d) := (hls_uniform_hard hd).bit

theorem centre_bit_hard (hd : Odd d) : BITHard (centre d) := (centre_uniform_hard hd).bit

end PlanarHgas.Circuits.FO
