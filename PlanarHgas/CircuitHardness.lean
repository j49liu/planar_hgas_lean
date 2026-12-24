import PlanarHgas.CircuitSubstitution
import PlanarHgas.CircuitNetwork
import PlanarHgas.ShiftedSupport

/-! Circuit hardness of the three fixed-degree field languages.
For GAS all bits are projections. The shifted family for Lyapunov
stability and centres uses conjunctions of two input bits as well.
The lower-bound transfers assume only the AC⁰ lower bound for majority. -/

namespace PlanarHgas.Circuits

open BitWords FixedField Polynomial

private def copy {n : ℕ} : Wire n → Circuit Empty n
  | .fixed b => .const b
  | .source i => .input i

private theorem eval_copy (w : Word) (z : Wire w.length) :
    eval Empty.elim w (copy z) = z.eval w := by cases z <;> rfl

def gasBit (d n j : ℕ) : Circuit Empty n := copy (wire d n j)

theorem gasBit_source {d n j : ℕ} (hj : j < FixedField.size d (pad n)) (i : Fin n) :
    gasBit d n j = .input i ↔ Position.mark d n j (some i.val) := by
  rw [Position.source_iff,and_iff_right hj]
  unfold gasBit
  cases wire d n j <;> simp [copy]

theorem gasBit_one {d n j : ℕ} (hj : j < FixedField.size d (pad n)) :
    gasBit d n j = .const true ↔ Position.mark d n j none := by
  rw [Position.one_iff,and_iff_right hj]
  unfold gasBit
  cases wire d n j <;> simp [copy]

noncomputable def gasMap (d : ℕ) : BitMap (project d) where
  arity n := FixedField.size d (pad n)
  bound := (C 128 * (X+1)^4 + 1) * C (4*(d+1))
  depth := 0
  bit n i := gasBit d n i.val
  length_le n := by
    simpa [FixedField.size] using Nat.mul_le_mul_right (4*(d+1)) (Nat.succ_le_succ (pad_le n))
  fits n i := by
    unfold gasBit
    cases wire d n i.val with
    | fixed => exact .const
    | source => exact .input
  correct w := by
    unfold project
    exact congrArg List.ofFn (funext fun i => eval_copy w _)

namespace ShiftedMap

open FixedField.Shifted

variable {n : ℕ}

def literal (i : Fin (n+1)) : Circuit Empty n :=
  Fin.cases (.const true) Circuit.input i

private theorem literal_eval (w : Word) (i : Fin (w.length+1)) :
    eval Empty.elim w (literal i) = true ↔ active w i.val := by
  cases i using Fin.cases with
  | zero => simp [literal,eval,active]
  | succ j => simp [literal,eval,active,Shifted.on]

private theorem literal_fits (i : Fin (n+1)) : Fits (n+2) 0 (literal i) := by
  cases i using Fin.cases with
  | zero => exact .const
  | succ => exact .input

/-- The constant test can equivalently be read from the position
predicate at the two-index probe, by Shifted.output_bit. -/
def term (mode : Bool) (d z : ℕ) (i j : Fin (n+1)) : Circuit Empty n :=
  if bitAt (output mode d (probe n i.val j.val)) z then
    .fan .all 2 (fun r => if r.val = 0 then literal i else literal j)
  else .const false

theorem probe_bit (n i j t : ℕ) :
    bitAt (probe n i j) t = true ↔ t < n ∧ (t + 1 = i ∨ t + 1 = j) := by
  by_cases h : t < n <;> simp [probe,bitAt,h]

theorem term_enabled (mode : Bool) (d z : ℕ) (i j : Fin (n+1)) :
    term mode d z i j ≠ .const false ↔ mark mode d (probe n i.val j.val) z := by
  rw [← output_bit]
  unfold term
  split <;> simp_all

private theorem term_eval (mode : Bool) (d z : ℕ) (w : Word) (i j : Fin (w.length+1)) :
    eval Empty.elim w (term mode d z i j) = true ↔
      active w i.val ∧ active w j.val ∧ mark mode d (probe w.length i.val j.val) z := by
  rw [← output_bit]
  unfold term
  split
  · rename_i h
    simp [eval,Op.eval,Fin.forall_fin_two,literal_eval,h]
  · rename_i h
    simp [eval,h]

def bit (mode : Bool) (d n z : ℕ) : Circuit Empty n :=
  .fan .any (n+1) (fun i => .fan .any (n+1) (fun j => term mode d z i j))

theorem bit_fits (mode : Bool) (d n z : ℕ) : Fits (n+2) 3 (bit mode d n z) := by
  refine .fan (by omega) fun i => .fan (by omega) fun j => ?_
  unfold term
  split
  · refine .fan (by omega) fun r => ?_
    split <;> exact literal_fits _
  · exact .const

theorem bit_eval (mode : Bool) (d z : ℕ) (w : Word) :
    eval Empty.elim w (bit mode d w.length z) = bitAt (output mode d w) z := by
  apply Bool.eq_iff_iff.mpr
  rw [output_bit,probe_iff (mark_supported mode d z) w]
  simp only [bit,eval,Op.eval,decide_eq_true_eq,term_eval]
  constructor
  · rintro ⟨i,j,hi,hj,hh⟩
    exact ⟨i.val,Nat.le_of_lt_succ i.isLt,j.val,Nat.le_of_lt_succ j.isLt,hi,hj,hh⟩
  · rintro ⟨i,hi,j,hj,h⟩
    exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩,h⟩

end ShiftedMap

noncomputable def shiftedMap (mode : Bool) (d : ℕ) : BitMap (Shifted.output mode d) where
  arity n := FixedField.size d (Shifted.bits n)
  bound := (C 16384 * (X+1)^4 + 1) * C (4*(d+1)) + (X + C 2)
  depth := 3
  bit n i := ShiftedMap.bit mode d n i.val
  length_le n := by
    rw [eval_add]
    apply le_trans _ (Nat.le_add_right _ _)
    simpa [FixedField.size] using Nat.mul_le_mul_right (4*(d+1))
      (Nat.succ_le_succ (Shifted.bits_le n))
  fits n i := by
    apply (ShiftedMap.bit_fits _ _ _ _).mono _ le_rfl
    rw [eval_add]
    apply le_trans _ (Nat.le_add_left _ _)
    simp
  correct w := by
    apply List.ext_getElem
    · rw [List.length_ofFn,Shifted.output_length]
    intro j hj hj'
    rw [List.getElem_ofFn]
    exact (ShiftedMap.bit_eval mode d j w).trans (by simp [bitAt,hj'])

variable {d : ℕ}

theorem gas_hard (hd : Odd d) : TC0Hard (FixedField.hgas d) :=
  (gasMap d).hard (b := false) (fun w => (project_spec hd w).symm)

theorem hls_hard (hd : 0 < d) : TC0Hard (FixedField.hls d) :=
  (shiftedMap false d).hard (b := true) (majority_iff_not_hls hd)

theorem centre_hard (hd : Odd d) : TC0Hard (FixedField.centre d) :=
  (shiftedMap true d).hard (b := true) (majority_iff_not_centre hd)

theorem gas_lower (hd : Odd d) (hm : ¬ AC0 majority) : ¬ AC0 (FixedField.hgas d) :=
  (gasMap d).lower (b := false) (fun w => (project_spec hd w).symm) hm

theorem hls_lower (hd : 0 < d) (hm : ¬ AC0 majority) : ¬ AC0 (FixedField.hls d) :=
  (shiftedMap false d).lower (b := true) (majority_iff_not_hls hd) hm

theorem centre_lower (hd : Odd d) (hm : ¬ AC0 majority) : ¬ AC0 (FixedField.centre d) :=
  (shiftedMap true d).lower (b := true) (majority_iff_not_centre hd) hm

/-- In the shared circuit model each majority gate in the source may
read earlier gate values. The target may likewise use adaptive oracle gates. -/
theorem TC0Hard.network {A L : Language} (h : TC0Hard A)
    (g : Network.Decides (fun _ : Unit => majority) L) :
    Network.Decides (fun _ : Unit => A) L :=
  Network.decides_iff.mpr (h L (Network.decides_iff.mp g))

end PlanarHgas.Circuits
