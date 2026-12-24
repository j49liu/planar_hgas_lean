import PlanarHgas.FPRayJet
import PlanarHgas.FPReverse

/-!
# Multiplicity of an isolated real root

For a valid label with interval (l,r), test whether the first j+1
derivatives vanish at the root. A Sturm query with weight
(t-l)(r-t) times their sum of squares detects failure of the test.
-/

namespace PlanarHgas.PositiveIsolation
open DenseRat Polynomial RayTest BitModel
open private squares_zero squares_nonneg positive_zero from PlanarHgas.RaySturm
open private jet_eq from PlanarHgas.RayJets

private theorem jet_iff {p : ℝ[X]} (hp : p ≠ 0) (x : ℝ) (n : ℕ) :
    (∀ j < n, jet p x j = 0) ↔ n ≤ p.rootMultiplicity x := by
  have h (j : ℕ) : jet p x j = 0 ↔ (taylor x p).coeff j = 0 := by
    rw [jet_eq,mul_eq_zero,or_iff_right (by positivity)]
  simp_rw [h]
  rw [← X_pow_dvd_iff,le_rootMultiplicity_iff hp]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨taylor (-x) q,?_⟩
    have he := congrArg (taylor (-x)) hq
    simpa [taylor_taylor,taylor_mul,taylor_X_pow,sub_eq_add_neg] using he
  · rintro ⟨q,hq⟩
    refine ⟨taylor x q,?_⟩
    rw [hq,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]

def weight (a : List ℤ) (l r : ℚ) (j : ℕ) : ℚ :=
  let w := DenseRat.mul [-(l*r),l+r,-1] (squares (asRat a) (j+1))
  if Sturm.positive (asRat a) w = 0 then 1 else 0

theorem weight_spec {a : List ℤ} {l r : ℚ} {x : ℝ}
    (hx : (RootLabel.mk (intPoly a) l r).represents x) (j : ℕ) :
    weight a l r j =
      if j < (poly (asRat a)).rootMultiplicity x then 1 else 0 := by
  simp only [RootLabel.represents,cast_intPoly] at hx
  let f := asRat a
  have hf : poly f ≠ 0 := fun h => hx.2.1 (by rw [show poly (asRat a) = 0 from h,eval_zero])
  let q := squares f (j+1)
  let w := DenseRat.mul [-(l*r),l+r,-1] q
  have hw (y : ℝ) : (poly w).eval y = (y-l)*(r-y)*(poly q).eval y := by
    unfold w
    rw [poly_mul,eval_mul]
    congr 1
    simp [poly_cons]
    ring
  have he : Sturm.positive f w = 0 ↔ j < (poly f).rootMultiplicity x := by
    rw [positive_zero hf,show j < (poly f).rootMultiplicity x ↔
      j+1 ≤ (poly f).rootMultiplicity x from Iff.rfl,← jet_iff hf,← squares_zero]
    constructor
    · intro h
      have hh := h x hx.2.2.2.1
      rw [hw] at hh
      exact le_antisymm (nonpos_of_mul_nonpos_right hh
        (mul_pos (sub_pos.mpr hx.1.1) (sub_pos.mpr hx.1.2))) (squares_nonneg _ _ _)
    · intro h y hy
      rw [hw]
      by_cases hm : y ∈ Set.Ioo (l:ℝ) r
      · rw [hx.2.2.2.2 y hm hy,show (poly q).eval x = 0 from h,mul_zero]
      · refine mul_nonpos_of_nonpos_of_nonneg ?_ (squares_nonneg _ _ _)
        apply not_lt.mp
        rw [mul_pos_iff]
        rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
        · exact hm ⟨sub_pos.mp h₁,sub_pos.mp h₂⟩
        · linarith [hx.1.1,hx.1.2]
  exact if_congr he rfl rfl

def multiplicity (a : List ℤ) (l r : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (deg (asRat a)), weight a l r j

theorem multiplicity_spec {a : List ℤ} {l r : ℚ} {x : ℝ}
    (hx : (RootLabel.mk (intPoly a) l r).represents x) :
    multiplicity a l r = ((poly (asRat a)).rootMultiplicity x : ℚ) := by
  let p := poly (asRat a)
  have hp : p ≠ 0 := fun h => hx.2.1 (by rw [cast_intPoly,show poly (asRat a) = 0 from h,
    eval_zero])
  have hd := natDegree_le_of_dvd (pow_rootMultiplicity_dvd p x) hp
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hd
  have he : (Finset.range p.natDegree).filter (· < p.rootMultiplicity x) =
      Finset.range (p.rootMultiplicity x) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_iff_right_of_imp (fun h => h.trans_le hd)
  simp only [multiplicity,weight_spec hx,deg_eq]
  rw [← Finset.sum_filter,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]

theorem multiplicity_fp :
    FP (fun t : LabelData => multiplicity t.1 t.2.1 t.2.2) := by
  let d (t : LabelData) := deg (asRat t.1)
  have hd : Small d := Small.denseDeg.compFP (asRat_fp.comp FP.id.fst)
  apply hd.sumRange (f := fun t j => weight t.1 t.2.1 t.2.2 j)
  have hk := (Small.cap FP.id.snd (hd.compFP FP.id.fst)).add (.const 1)
  have hp := asRat_fp.comp (FP.id (A := LabelData × ℕ)).fst.fst
  have hw : FP (fun t : LabelData × ℕ =>
      [-(t.1.2.1*t.1.2.2),t.1.2.1+t.1.2.2,-1]) :=
    (FP.id.fst.snd.fst.qmul FP.id.fst.snd.snd).qneg.cons
      ((FP.id.fst.snd.fst.qadd FP.id.fst.snd.snd).cons (.const [-1]))
  have hw' := mul_fp.comp (hw.pair (hp.jet hk).snd)
  apply (((positive_fp.comp (hp.pair hw')).ieq (.const 0)).cond (.const 1) (.const 0)).congr
  simp [weight]

end PlanarHgas.PositiveIsolation
