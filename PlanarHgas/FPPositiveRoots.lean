import PlanarHgas.PositiveIsolation
import PlanarHgas.RootMultiplicityTest

/-! A polynomial-time list of isolating intervals for the positive real
roots of an integer polynomial, with their multiplicities as weights. -/

namespace PlanarHgas.PositiveIsolation
open DenseRat Polynomial BitModel

theorem height_fp : FP height := by
  apply (Small.emit.add (.const 1)).powTwo.toRat.congr
  simp [height]

private abbrev Input := List ℤ × ℕ
private abbrev State := ℕ × ℕ

theorem step_fp : FP (fun t : Input × State => step t.1.1 t.1.2 t.2) := by
  have hm : FP (fun t : Input × State => midpoint t.1.1 t.2) :=
    ((((FP.const 2).qmul FP.id.snd.fst.toRat).qadd (.const 1)).qmul
      (height_fp.comp FP.id.fst.fst)).qdiv ((FP.const 2).qmul FP.id.snd.snd.toRat)
  have hc := intervalCount_fp.comp
    ((asRat_fp.comp FP.id.fst.fst).pair ((FP.const 0).pair hm))
  have hl := (FP.const 2).nmul (FP.id (A := Input × State)).snd.fst
  have hd := (FP.const 2).nmul (FP.id (A := Input × State)).snd.snd
  apply ((FP.id.fst.snd.toInt.ilt hc).cond (hl.pair hd) ((hl.nadd (.const 1)).pair hd)).congr
  simp [step]

theorem finalCell_fp : FP (fun t : Input => cell t.1 t.2 (rounds t.1)) := by
  have hn : Small (fun t : Input => rounds t.1) :=
    (((Small.emit.add (.const 1)).add Small.sepBits).add (.const 2)).compFP FP.id.fst
  obtain ⟨p,hp⟩ := hn.bound
  apply hn.fp.iterate (.const (0,1)) step_fp p (C 2*p+C 3) hp
  intro t j hj
  change bits (cell t.1 t.2 j) ≤ _
  obtain ⟨h₁,h₂⟩ := cell_size t.1 t.2 j
  change bits (cell t.1 t.2 j).1 + bits (cell t.1 t.2 j).2 ≤ _
  rw [bits_nat,bits_nat,h₂,Nat.size_pow,
    eval_add,eval_mul,eval_C,eval_C]
  have := Nat.size_le.mpr h₁
  have := hp t
  omega

theorem interval_fp : FP (fun t : Input => interval t.1 t.2) := by
  have h := (height_fp.comp (FP.id (A := Input)).fst).qdiv finalCell_fp.snd.toRat
  exact ((finalCell_fp.fst.toRat.qsub (.const 1)).qmul h).pair
    ((finalCell_fp.fst.toRat.qadd (.const 2)).qmul h)

def summand (a : List ℤ) (j : ℕ) : Summand :=
  let s := interval a j
  (multiplicity a s.1 s.2,a,s)

theorem summand_fp : FP (fun t : Input => summand t.1 t.2) := by
  have h := (FP.id (A := Input)).fst.pair interval_fp
  exact (multiplicity_fp.comp h).pair h

/-- Cap the loop by the degree, including when the input polynomial is zero. -/
def labels (a : List ℤ) : List Summand :=
  List.ofFn (fun i : Fin (min (count a) (deg (asRat a))) => summand a i.val)

theorem labels_fp : FP labels := by
  have h : FP count := ((positive_fp.comp (asRat_fp.pair (.const [0,1]))).idiv (.const 4)).toNat
  have hn := Small.cap h asRat_fp.degree
  obtain ⟨p,hp⟩ := hn.bound
  exact hn.fp.ofFn summand_fp p hp

private theorem ofFn_value (b : ℚ) {n : ℕ} (t : Fin n → Summand) (x : Fin n → ℝ)
    (h : ∀ i, (labelOf (t i)).represents (x i)) :
    (algInput b (List.ofFn t)).hasValue ((b:ℝ) + ∑ i, ((t i).1:ℝ)*x i) := by
  induction n with
  | zero => simp [value_nil]
  | succ n ih =>
    rw [List.ofFn_succ,value_cons,Fin.sum_univ_succ,add_left_comm]
    exact ⟨_,_,h 0,ih (fun i => t i.succ) (fun i => x i.succ) (fun i => h i.succ),rfl⟩

theorem labels_spec {a : List ℤ} (ha : poly (asRat a) ≠ 0) (b : ℚ) :
    (algInput b (labels a)).hasValue
      ((b:ℝ) + ∑ x ∈ roots a, ((poly (asRat a)).rootMultiplicity x : ℝ)*x) := by
  have h : (roots a).card ≤ deg (asRat a) := by
    rw [deg_eq]
    exact (Finset.card_filter_le _ _).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))
  rw [labels,count_eq ha,min_eq_left h]
  let s := roots a
  let e := (s.orderIsoOfFin rfl).toEquiv
  let f (x : ℝ) := ((poly (asRat a)).rootMultiplicity x : ℝ)*x
  have he : ∑ i, f (e i) = ∑ x ∈ s, f x :=
    (e.sum_comp (fun x => f x.val)).trans (Finset.sum_coe_sort s f)
  have hs (i : Fin s.card) : (labelOf (summand a i.val)).represents (e i) :=
    interval_spec ha i
  have hw (i : Fin s.card) : ((summand a i.val).1 : ℝ)*(e i) = f (e i) := by
    have hm := multiplicity_spec (interval_spec ha i)
    dsimp only [summand]
    rw [hm,Rat.cast_natCast]
    rfl
  have hv := ofFn_value b (fun i : Fin s.card => summand a i.val) (fun i => e i) hs
  simp_rw [hw] at hv
  rw [he] at hv
  exact hv

end PlanarHgas.PositiveIsolation
