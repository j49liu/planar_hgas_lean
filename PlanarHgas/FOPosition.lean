import PlanarHgas.FOIndex
import PlanarHgas.MajorityPosition

/-! Index formulas for the exact length and for the constant and
copy wires of the fixed odd-degree GAS projection. -/

namespace PlanarHgas.Circuits.FO

open FixedField FixedField.Position Counting BitWords

variable {A : Type} {Γ : Context A} {O : Language} {n k h t i j y m : A → ℕ}

theorem Term.sigma (hn : Term Γ n) (hi : Term Γ i) :
    Term Γ (fun a => PlanarHgas.sigma (n a) (i a)) :=
  (((Term.const 2 |>.mul (hn.pow 2)).add (.const 1)).mul hi).add (hi.pow 2)

theorem highest_def (hn : Term Γ n) (hh : Term Γ h) :
    Form O Γ (fun a => highest (n a) (h a)) := by
  unfold highest
  apply Form.or ((Form.eq hn (.const 0)).and (.eq hh (.const 0)))
  apply Form.and (.bit hn hh)
  apply Form.all hn
  exact (Form.lt hh.fst .snd).imp (.not (.bit hn.fst .snd))

theorem padding_def (hh : Term Γ h) (hm : Term Γ m) :
    Form O Γ (fun a => padding (h a) (m a)) := by
  have he := ((Term.const 4 |>.mul (hh.add (.const 1))).add (.const 3))
  unfold padding
  apply Form.and (.bit hm he)
  apply Form.all hm
  exact (Form.bit hm.fst .snd).imp (.eq .snd he.fst)

theorem middle_def (hn : Term Γ n) (ht : Term Γ t) :
    Form O Γ (fun a => middle (n a) (t a)) :=
  ((Form.eq hn (.const 0)).and (.eq ht (.const 0))).or
    ((Form.lt ((Term.const 2).mul ht) hn).and (.le hn (((Term.const 2).mul ht).add (.const 2))))

theorem pad_bound_def (hn : Term Γ n) (c : ℕ) :
    Term Γ (fun a => c*((n a)+1)^4) :=
  (Term.const c).mul ((hn.add (.const 1)).pow 4)

theorem gas_length_def (d : ℕ) (hn : Term Γ n) (hm : Term Γ m) :
    Form O Γ (fun a => lengthRule d (n a) (m a)) := by
  unfold lengthRule
  apply Form.ex hn
  apply Form.ex (pad_bound_def hn.fst 128)
  exact (highest_def hn.fst.fst Term.snd.fst).and
    ((padding_def Term.snd.fst .snd).and
      (.eq hm.fst.fst ((Term.snd.add (.const 1)).mul (.const (4*(d+1))))))

theorem ePos_def (hn : Term Γ n) (hk : Term Γ k) (hy : Term Γ y) :
    Form O Γ (fun a => ePos (n a) (k a) (y a)) := by
  unfold ePos
  apply Form.ex hn
  exact (Form.le (.const 1) .snd).and (.eq (hy.fst.add (hk.fst.mul (hn.fst.sigma .snd)))
    (hk.mul (hn.sigma hn)).fst)

theorem highPos_def (hn : Term Γ n) (hk : Term Γ k) (hy : Term Γ y) (hi : Term Γ i) :
    Form O Γ (fun a => highPos (n a) (k a) (y a) (i a)) := by
  unfold highPos
  apply Form.ex hn
  exact (Form.le (.const 1) .snd).and ((Form.lt .snd (hi.fst.add (.const 1))).and
    (.eq (hy.fst.add (hk.fst.mul (hn.fst.sigma .snd)))
      (hk.mul ((hn.sigma (hi.add (.const 1))).add (hn.sigma hn))).fst))

theorem midPos_def (hn : Term Γ n) (hk : Term Γ k) (ht : Term Γ t) (hy : Term Γ y) :
    Form O Γ (fun a => midPos (n a) (k a) (t a) (y a)) := by
  unfold midPos
  apply Form.ex hy
  exact (Form.eq hy.fst ((hk.mul (hn.sigma hn)).fst.add .snd)).and (.bit ht.fst .snd)

private theorem matches_def (hn : Term Γ n) (hk : Term Γ k) (ht : Term Γ t) (hr : Term Γ y)
    (l : Label) {s : A → Option ℕ} (hs : (∀ a, s a = none) ∨
      ∃ f, Term Γ f ∧ ∀ a, s a = some (f a)) :
    Form O Γ (fun a => matchesBit (n a) (k a) (t a) (y a) l (s a)) := by
  have h₀ := hk.mul (hn.sigma hn)
  have h₁ := hk.mul ((hn.sigma hn).add (.const 1))
  rcases hs with h|⟨f,hf,h⟩
  · simp only [h,matchesBit]
    apply Form.or ((Form.eq hr (.const 0)).and (.const _ _ _))
    apply Form.ex hr
    apply Form.and (.eq hr.fst (Term.snd.add (.const 1)))
    cases l with
    | zero | minusA => exact .const _ _ False
    | one => exact .eq .snd (.const 0)
    | minusE => exact ePos_def hn.fst hk.fst .snd
    | plusB =>
      exact (Form.lt .snd h₀.fst).or ((Form.le h₀.fst .snd).and ((Form.lt .snd h₁.fst).and
        (midPos_def hn.fst hk.fst ht.fst .snd)))
  · simp only [h,matchesBit]
    apply Form.ex hr
    apply Form.and (.eq hr.fst (Term.snd.add (.const 1)))
    cases l with
    | zero | one | minusE => exact .const _ _ False
    | minusA => exact .eq (hk.mul (hn.sigma (hf.add (.const 1)))).fst .snd
    | plusB => exact (Form.le h₁.fst .snd).and (highPos_def hn.fst hk.fst .snd hf.fst)

private theorem matches_label (d u : ℕ) (row den : Bool) (hn : Term Γ n)
    (hk : Term Γ k) (ht : Term Γ t) (hr : Term Γ y)
    {s : A → Option ℕ} (hs : (∀ a, s a = none) ∨ ∃ f, Term Γ f ∧ ∀ a, s a = some (f a)) :
    Form O Γ (fun a => matchesBit (n a) (k a) (t a) (y a) (labelRule d (n a) row u den) (s a)) := by
  have hz : Form O Γ (fun a => n a = 0) := .eq hn (.const 0)
  have h₀ := matches_def (O := O) hn hk ht hr (labelRule d 0 row u den) hs
  have h₁ := matches_def (O := O) hn hk ht hr (labelRule d 1 row u den) hs
  apply ((hz.and h₀).or (hz.not.and h₁)).congr
  intro a
  by_cases h : n a = 0 <;> simp [labelRule,h]

theorem gas_mark_def (d : ℕ) (hn : Term Γ n) (hj : Term Γ j)
    {s : A → Option ℕ} (hs : (∀ a, s a = none) ∨ ∃ f, Term Γ f ∧ ∀ a, s a = some (f a)) :
    Form O Γ (fun a => mark d (n a) (j a) (s a)) := by
  unfold mark
  apply Form.ex hn
  apply Form.ex (pad_bound_def hn.fst 128)
  apply Form.ex hn.fst.fst
  apply Form.and
  · exact (highest_def hn.fst.fst.fst Term.snd.fst.fst).and
      ((padding_def Term.snd.fst.fst Term.snd.fst).and (middle_def hn.fst.fst.fst .snd))
  apply Form.fixedEx (d := d)
  intro u _
  apply Form.ex Term.snd.fst
  apply Form.boolEx
  intro row
  apply Form.boolEx
  intro den
  apply Form.and (.eq hj.fst.fst.fst.fst
    (((Term.snd.fst.fst.add (.const 1)).mul (.const (slot d row u den))).add .snd))
  apply matches_label d u row den hn.fst.fst.fst.fst (Term.snd.fst.fst.fst.add (.const 1))
    Term.snd.fst .snd
  rcases hs with h|⟨f,hf,h⟩
  · exact Or.inl (fun _ => h _)
  · exact Or.inr ⟨_,hf.fst.fst.fst.fst,fun _ => h _⟩

theorem gas_bit_def {w : A → Word} (d : ℕ) (hw : Source O Γ w) (hj : Term Γ j) :
    Form O Γ (fun a => bitAt (project d (w a)) (j a) = true) := by
  simp only [Position.output_bit]
  apply Form.or (gas_mark_def d hw.length hj (Or.inl (fun _ => rfl)))
  have he : Form O Γ (fun a => ∃ i ≤ (w a).length, i < (w a).length ∧
      mark d (w a).length (j a) (some i) ∧ bitAt (w a) i = true) := by
    apply Form.ex hw.length
    exact (Form.lt .snd hw.length.fst).and
      ((gas_mark_def d hw.length.fst hj.fst (Or.inr ⟨_,.snd,fun _ => rfl⟩)).and
        (hw.fst.read .snd))
  apply he.congr
  intro a
  exact ⟨fun ⟨i,_,h,h'⟩ => ⟨i,h,h'⟩,fun ⟨i,h,h'⟩ => ⟨i,h.le,h,h'⟩⟩

end PlanarHgas.Circuits.FO
