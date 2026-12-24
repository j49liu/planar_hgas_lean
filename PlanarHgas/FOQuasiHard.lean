import PlanarHgas.QuasiProjection

/-! Uniform fixed-type hardness and completeness. The bit formula
handles out-of-range addresses as well as the empty input. -/

namespace PlanarHgas.FixedQuasi
open BitWords FixedField

def bitRule (p q d : ℕ) (w : Word) (m j r : ℕ) : Prop :=
  0 < w.length ∧
    if j%2 = 1 then digit (false,divisor p q d j) r = true
    else r ≤ m ∧ bitAt (FixedField.project d w) ((m+1)*source d j+r) = true

theorem select_iff (p q d : ℕ) (w : Word) (j r : ℕ) :
    bitRule p q d w (pad w.length) j r ↔ (selectWire p q d w.length j r).eval w = true := by
  by_cases hn : w.length = 0
  · simp [bitRule,selectWire,hn,Wire.eval]
  have hv := Nat.pos_of_ne_zero hn
  rw [bitRule,and_iff_right hv,selectWire,if_neg hn]
  split
  · rfl
  split
  · rename_i hr
    have hs : source d j < 4*(d+1) := by
      let row := decide (d+1 ≤ j/2)
      let i := j/2 - if row then d+1 else 0
      exact slot_lt row false (⟨d-i,by omega⟩ : Fin (d+1))
    have hi := Nat.mul_le_mul_left (pad w.length+1) hs
    rw [Nat.mul_succ] at hi
    rw [and_iff_right hr,FixedField.project_bit _ _ _ (by unfold FixedField.size; omega)]
  · rename_i hr
    simp [hr,Wire.eval]

theorem output_bit (p q d : ℕ) (w : Word) (i : ℕ) :
    bitAt (project p q d w) i = true ↔
      ∃ j ≤ 4*(d+1)-1, ∃ r ≤ span p q w.length,
        i = (span p q w.length+1)*j+r ∧ bitRule p q d w (pad w.length) j r := by
  constructor
  · intro h
    have hi : i < FixedField.size d (span p q w.length) := by
      by_contra! he
      rw [bitAt,List.getElem?_eq_none (by rw [project_length]; exact he)] at h
      contradiction
    let v := span p q w.length+1
    have hj : i/v < 4*(d+1) := by
      apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      rwa [Nat.mul_comm]
    have hr : i%v ≤ span p q w.length := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    refine ⟨i/v,by omega,i%v,hr,(Nat.div_add_mod i v).symm,?_⟩
    rw [select_iff]
    simpa only [bitAt,project,List.getElem?_ofFn,dif_pos hi,Option.getD_some,wire,v] using h
  · rintro ⟨j,hj,r,hr,rfl,ht⟩
    rw [project_digit p q d w (by omega : j < 4*(d+1)) hr]
    exact (select_iff ..).mp ht

end PlanarHgas.FixedQuasi

namespace PlanarHgas.Circuits.FO
open FixedField BitWords

variable {A : Type} {Γ : Context A} {O : Language}
  {w : A → Word} {i m n r : A → ℕ}

private theorem with_pad {P : A → ℕ → Prop} (hn : Term Γ n)
    (h : Form O Γ.up (fun a => P a.1 a.2)) :
    Form O Γ (fun a => P a (pad (n a))) := by
  have hm : Form O Γ.up (fun a => a.2 = pad (n a.1)) := by
    apply (gas_length_def 0 hn.fst ((Term.snd.add (.const 1)).mul (.const 4))).congr
    intro a
    rw [Position.lengthRule_iff,FixedField.size]
    omega
  apply (Form.ex (p := fun a j => j = pad (n a) ∧ P a j)
    (pad_bound_def hn 128) (hm.and h)).congr
  intro a
  simp [pad_le]

private theorem digit_def (c : ℕ) (hr : Term Γ r) :
    Form O Γ (fun a => digit (false,c) (r a) = true) := by
  apply (Form.ex (p := fun a i => r a = i+1 ∧ c.testBit i = true)
    hr ((Form.eq hr.fst (Term.snd.add (.const 1))).and (Form.bit (.const c) .snd))).congr
  intro a
  cases r a <;> simp [digit]

private theorem weighted_select (p q d j : ℕ) (hw : Source O Γ w)
    (hm : Term Γ m) (hr : Term Γ r) :
    Form O Γ (fun a => FixedQuasi.bitRule p q d (w a) (m a) j (r a)) := by
  unfold FixedQuasi.bitRule
  apply (Form.lt (.const 0) hw.length).and
  by_cases h : j%2 = 1
  · simp only [if_pos h]
    exact digit_def _ hr
  · simp only [if_neg h]
    exact (Form.le hr hm).and
      (gas_bit_def d hw (((hm.add (.const 1)).mul (.const (FixedQuasi.source d j))).add hr))

theorem qhgas_bit_def (p q d : ℕ) (hw : Source O Γ w) (hi : Term Γ i) :
    Form O Γ (fun a => bitAt (FixedQuasi.project p q d (w a)) (i a) = true) := by
  simp only [FixedQuasi.output_bit,FixedQuasi.span]
  apply with_pad (P := fun a m => ∃ j ≤ 4*(d+1)-1, ∃ r ≤ m+(p+q),
    i a = (m+(p+q)+1)*j+r ∧ FixedQuasi.bitRule p q d (w a) m j r) hw.length
  apply Form.fixedEx
  intro j _
  apply Form.ex (Term.snd.add (.const (p+q)))
  exact (Form.eq hi.fst.fst
    ((((Term.snd.fst.add (.const (p+q))).add (.const 1)).mul (.const j)).add .snd)).and
      (weighted_select p q d j hw.fst.fst Term.snd.fst .snd)

theorem qhgas_length_def (p q d : ℕ) (hn : Term Γ n) (hi : Term Γ i) :
    Form O Γ (fun a => i a = FixedField.size d (FixedQuasi.span p q (n a))) :=
  with_pad (P := fun a m => i a = (m+(p+q)+1)*(4*(d+1))) hn
    (.eq hi.fst (((Term.snd.add (.const (p+q))).add (.const 1)).mul (.const (4*(d+1)))))

variable {p q δ d : ℕ}

theorem implements_qhgas (hp : Odd p) (hq : Odd q) (hc : p.Coprime q)
    (he : p+q+δ = p*q*(d+1)) (hd : Odd d) : Implements (FixedQuasi.qhgas p q δ) := by
  intro A Γ w hw
  exact (Form.oracle_length (f := fun a => FixedQuasi.project p q d (w a))
    ((((pad_bound_def hw.length 128).add (.const (p+q))).add (.const 1)).mul (.const (4*(d+1))))
    (fun _ => FixedQuasi.project_length_le ..)
    ((qhgas_length_def p q d hw.length.fst .snd).congr (fun _ => by rw [FixedQuasi.project_length]))
    (qhgas_bit_def p q d hw.fst .snd)).congr (fun _ => FixedQuasi.project_spec hp hq hc he hd _)

theorem qhgas_complete (hp : Odd p) (hq : Odd q) (hc : p.Coprime q)
    {n : ℕ} (he : p+q+δ = p*q*n) (hn : Even n) :
    Decides majority (FixedQuasi.qhgas p q δ) ∧ Hard (FixedQuasi.qhgas p q δ) := by
  refine ⟨qhgas_uniform p q δ,?_⟩
  have hn' : 0 < n := by
    have := hp.pos
    by_contra! h
    rw [show n = 0 by omega,mul_zero] at he
    omega
  have hd : Odd (n-1) := Nat.Even.sub_odd hn' hn odd_one
  exact BITHard.hard (UniformHard.bit (Implements.hard
    (implements_qhgas hp hq hc (by rwa [Nat.sub_add_cancel hn']) hd)))

end PlanarHgas.Circuits.FO
