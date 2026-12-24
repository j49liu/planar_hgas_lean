import PlanarHgas.FOPosition
import PlanarHgas.ShiftedPosition

/-! Bounded formulas for both shifted reductions. Positions belonging
to off-diagonal products read two source bits. -/

namespace PlanarHgas.Circuits.FO

open FixedField FixedField.Shifted BitWords

variable {A : Type} {Γ : Context A} {O : Language} {w : A → Word}
  {n h m k t y i j : A → ℕ}

private theorem layout_def (hn : Term Γ n) (hh : Term Γ h) (hk : Term Γ k)
    (hm : Term Γ m) (ht : Term Γ t) :
    Form O Γ (fun a => layout (n a) (h a) (k a) (m a) (t a)) := by
  have h₁ := hh.add (.const 1)
  have h₂ := ((Term.const 4).mul hk).add (.const 6)
  unfold layout spacingRule widthRule
  apply Form.and (highest_def hn hh)
  apply Form.and (((Form.le h₁ (.const 2)).and (.eq hk (.const 2))).or
    ((Form.le (.const 2) h₁).and (.eq hk h₁)))
  refine Form.and ?_ (middle_def hn ht)
  apply Form.or ((Form.eq hn (.const 0)).and (.eq hm (.const 1)))
  apply Form.and (.lt (.const 0) hn)
  apply Form.and (.bit hm h₂)
  apply Form.all hm
  exact (Form.bit hm.fst .snd).imp (.eq .snd h₂.fst)

theorem shifted_length_def (d : ℕ) (hn : Term Γ n) (hj : Term Γ j) :
    Form O Γ (fun a => lengthRule d (n a) (j a)) := by
  unfold lengthRule
  apply Form.ex hn
  apply Form.ex (hn.fst.add (.const 2))
  apply Form.ex (pad_bound_def hn.fst.fst 16384)
  apply Form.ex hn.fst.fst.fst
  exact (layout_def hn.fst.fst.fst.fst Term.snd.fst.fst.fst Term.snd.fst.fst
    Term.snd.fst .snd).and
    (.eq hj.fst.fst.fst.fst ((Term.snd.fst.add (.const 1)).mul (.const (4*(d+1)))))

private theorem on_def (hw : Source O Γ w) (hi : Term Γ i) :
    Form O Γ (fun a => Shifted.on (w a) (i a)) := by
  unfold Shifted.on
  apply Form.ex hi
  exact (Form.eq hi.fst (Term.snd.add (.const 1))).and (hw.fst.read .snd)

private theorem a_def (hw : Source O Γ w) (hk : Term Γ k) (hy : Term Γ y) :
    Form O Γ (fun a => aPos (w a) (k a) (y a)) := by
  unfold aPos
  apply Form.ex hw.length
  exact (Form.le (.const 1) .snd).and ((on_def hw.fst .snd).and
    (.eq (hk.fst.mul (hw.length.fst.sigma .snd)) hy.fst))

private theorem b_def (hw : Source O Γ w) (hk : Term Γ k) (ht : Term Γ t) (hy : Term Γ y) :
    Form O Γ (fun a => bPos (w a) (k a) (t a) (y a)) := by
  have hn := hw.length
  have h₀ := hk.mul (hn.sigma hn)
  have h₁ := hk.mul ((hn.sigma hn).add (.const 1))
  simp only [bPos]
  apply Form.or (.lt hy h₀)
  apply Form.or ((Form.le h₀ hy).and ((Form.lt hy h₁).and (midPos_def hn hk ht hy)))
  apply Form.and (.le h₁ hy)
  apply Form.ex hn
  apply Form.ex hn.fst
  apply Form.and (.le (.const 1) .snd)
  apply Form.and (.lt .snd Term.snd.fst)
  apply Form.and (on_def hw.fst.fst Term.snd.fst)
  exact .eq (hy.fst.fst.add (hk.fst.fst.mul (hn.fst.fst.sigma .snd)))
    (hk.fst.fst.mul ((hn.fst.fst.sigma Term.snd.fst).add (hn.sigma hn).fst.fst))

private theorem carry_def (hi : Term Γ i) (hj : Term Γ j) (hy : Term Γ y) (ht : Term Γ t) :
    Form O Γ (fun a => y a + (if i a = j a then 0 else 1) = t a) := by
  have he : Form O Γ (fun a => i a = j a) := .eq hi hj
  apply ((he.and (.eq hy ht)).or (he.not.and (.eq (hy.add (.const 1)) ht))).congr
  intro a
  by_cases h : i a = j a <;> simp [h]

private theorem square_def (hw : Source O Γ w) (hk : Term Γ k) (hy : Term Γ y) :
    Form O Γ (fun a => aSquarePos (w a) (k a) (y a)) := by
  have hn := hw.length
  simp only [aSquarePos]
  apply Form.ex hn
  apply Form.ex hn.fst
  apply Form.and (.le (.const 1) Term.snd.fst)
  apply Form.and (.le Term.snd.fst .snd)
  apply Form.and (on_def hw.fst.fst Term.snd.fst)
  apply Form.and (on_def hw.fst.fst .snd)
  exact carry_def Term.snd.fst .snd
    (hk.fst.fst.mul ((hn.fst.fst.sigma Term.snd.fst).add (hn.fst.fst.sigma .snd))) hy.fst.fst

private theorem esq_def (hn : Term Γ n) (hk : Term Γ k) (hy : Term Γ y) :
    Form O Γ (fun a => eSquarePos (n a) (k a) (y a)) := by
  unfold eSquarePos
  apply Form.ex hn
  apply Form.ex hn.fst
  apply Form.and (.le (.const 1) Term.snd.fst)
  apply Form.and (.le Term.snd.fst .snd)
  apply (carry_def Term.snd.fst .snd
    (hk.mul ((hn.sigma hn).add (hn.sigma hn))).fst.fst
    (hy.fst.fst.add (hk.fst.fst.mul
      ((hn.fst.fst.sigma Term.snd.fst).add (hn.fst.fst.sigma .snd))))).congr
  exact fun _ => eq_comm

private theorem join_def {lo hi : A → ℕ → Prop} (hm : Term Γ m) (hy : Term Γ y)
    (hl : Form O Γ (fun a => lo a (y a))) (hh : Form O Γ.up (fun a => hi a.1 a.2)) :
    Form O Γ (fun a => joinPos (m a) (y a) (lo a) (hi a)) := by
  unfold joinPos
  apply Form.or ((Form.lt hy hm).and hl)
  apply Form.ex hy
  exact (Form.eq hy.fst (hm.fst.add .snd)).and hh

private theorem u_def (hw : Source O Γ w) (hk : Term Γ k) (hm : Term Γ m) (hy : Term Γ y) :
    Form O Γ (fun a => uPos (w a) (k a) (m a) (y a)) := by
  unfold uPos
  apply Form.and (.lt (.const 0) hw.length)
  apply join_def hm hy
  · exact ePos_def hw.length hk hy
  · exact a_def hw.fst hk.fst .snd

private theorem v_def (hw : Source O Γ w) (hk : Term Γ k) (hm : Term Γ m)
    (ht : Term Γ t) (hy : Term Γ y) :
    Form O Γ (fun a => vPos (w a) (k a) (m a) (t a) (y a)) := by
  unfold vPos
  apply Form.or ((Form.eq hw.length (.const 0)).and (.eq hy (.const 0)))
  apply Form.and (.lt (.const 0) hw.length)
  apply join_def ((Term.const 2).mul hm) hy
  · apply join_def (hm.add (.const 1)) hy
    · exact esq_def hw.length hk hy
    · exact b_def hw.fst hk.fst ht.fst .snd
  · exact square_def hw.fst hk.fst .snd

private theorem signed_def (hw : Source O Γ w) (hk : Term Γ k) (ht : Term Γ t)
    (hr : Term Γ y) (e : Entry) :
    Form O Γ (fun a => signedBit (w a) (k a) (t a) (y a) e) := by
  have hm := (((Term.const 2).mul hk).mul (hw.length.sigma hw.length)).add (.const 2)
  unfold signedBit
  apply Form.or ((Form.eq hr (.const 0)).and (.const _ _ _))
  apply Form.ex hr
  apply Form.and (.eq hr.fst (Term.snd.add (.const 1)))
  cases e with
  | zero => exact .const _ _ False
  | one => exact .eq .snd (.const 0)
  | u | minusU => exact u_def hw.fst hk.fst hm.fst .snd
  | minusV => exact v_def hw.fst hk.fst hm.fst ht.fst .snd

theorem shifted_mark_def (mode : Bool) (d : ℕ) (hw : Source O Γ w) (hj : Term Γ j) :
    Form O Γ (fun a => mark mode d (w a) (j a)) := by
  have hn := hw.length
  simp only [mark]
  apply Form.ex hn
  apply Form.ex (hn.fst.add (.const 2))
  apply Form.ex (pad_bound_def hn.fst.fst 16384)
  apply Form.ex hn.fst.fst.fst
  apply Form.and (layout_def hn.fst.fst.fst.fst Term.snd.fst.fst.fst Term.snd.fst.fst
    Term.snd.fst .snd)
  apply Form.fixedEx (d := d)
  intro u _
  apply Form.ex Term.snd.fst
  apply Form.boolEx
  intro row
  apply Form.boolEx
  intro den
  apply Form.and (.eq hj.fst.fst.fst.fst.fst
    (((Term.snd.fst.fst.add (.const 1)).mul (.const (slot d row u den))).add .snd))
  exact signed_def hw.fst.fst.fst.fst.fst Term.snd.fst.fst.fst Term.snd.fst .snd _

theorem shifted_bit_def (mode : Bool) (d : ℕ) (hw : Source O Γ w) (hj : Term Γ j) :
    Form O Γ (fun a => bitAt (output mode d (w a)) (j a) = true) :=
  (shifted_mark_def mode d hw hj).congr (fun a => (output_bit mode d (w a) _).symm)

end PlanarHgas.Circuits.FO
