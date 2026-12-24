import PlanarHgas.FPReverseTaylor
import PlanarHgas.PoleBoxes
import PlanarHgas.SubdivisionBounds

/-! Polynomial-cost square subdivision and clustering. The packing
estimate bounds each intermediate list, independently of the depth. -/

namespace PlanarHgas.BitModel

open DenseRat Subdivision Polynomial

variable {A B : Type} [Width A] [Width B]

theorem list_bits_bound {u : List A} {k : ℕ} (h : ∀ x ∈ u, bits x ≤ k) :
    bits u ≤ u.length * (k+1) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    specialize ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x List.mem_cons_self
    rw [bits_cons,List.length_cons,Nat.succ_mul]
    omega

theorem FP.filterWith {v : A → List B} {f : A × B → Bool} (hv : FP v) (hf : FP f) :
    FP (fun a => (v a).filter fun b => f (a,b)) := by
  apply (FP.id.snd.map.comp (hf.filter.comp hv.attachInput)).congr
  intro a
  generalize v a = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.filter_cons]
    split <;> simp_all

theorem close_fp : FP (fun t : ℚ × Point × Point => close t.1 t.2.1 t.2.2) :=
  (norm2_fp.comp ((FP.id.snd.fst.fst.qsub FP.id.snd.snd.fst).pair
    (FP.id.snd.fst.snd.qsub FP.id.snd.snd.snd))).qlt ((FP.const 2).qmul FP.id.fst).qsquare

theorem cluster_fp : FP (fun t : ℚ × List Point => cluster t.1 t.2) := by
  let step := fun t : (ℚ × List Point) × Point × List Point =>
    if t.2.2.any (close t.1.1 t.2.1) then t.2.2 else t.2.1 :: t.2.2
  have hs : FP step :=
    (FP.id.snd.snd.anyWith (close_fp.comp
      (FP.id.fst.fst.fst.pair (FP.id.fst.snd.fst.pair FP.id.snd)))).cond
      FP.id.snd.snd (FP.id.snd.fst.cons FP.id.snd.snd)
  have he (t : ℚ × List Point) (s : List Point) :
      fold step t [] s = cluster t.1 s ∧ bits (fold step t [] s) ≤ bits s := by
    induction s with
    | nil => exact ⟨rfl,le_rfl⟩
    | cons x s ih =>
      change step (t,x,fold step t [] s) = _ ∧ bits (step (t,x,fold step t [] s)) ≤ _
      rw [cluster]
      have h := ih.2
      rw [ih.1] at h ⊢
      refine ⟨rfl,?_⟩
      unfold step
      split <;> simp only [bits_cons] <;> omega
  apply (FP.reduce FP.id.snd (.const []) hs X ?_).congr (fun x => (he x _).1)
  intro x s hx
  rw [eval_X]
  exact (he x s).2.trans ((bits_suffix hx).trans (Nat.le_add_left ..))

theorem children_fp : FP (fun t : ℚ × Point => children t.1 t.2) := by
  have hx := (FP.id (A := ℚ × Point)).snd.fst
  have hy := (FP.id (A := ℚ × Point)).snd.snd
  have h := (FP.id (A := ℚ × Point)).fst
  exact ((hx.qsub h).pair (hy.qsub h)).cons (((hx.qsub h).pair (hy.qadd h)).cons
    (((hx.qadd h).pair (hy.qsub h)).cons (((hx.qadd h).pair (hy.qadd h)).cons (.const []))))

theorem Small.maximum {f g : A → ℕ} (hf : Small f) (hg : Small g) :
    Small (fun a => max (f a) (g a)) := by
  obtain ⟨p,hp⟩ := (hf.add hg).bound
  exact ⟨hf.fp.nmax hg.fp,p,fun a => (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans
    (hp a)⟩

theorem Small.enlarge : Small enlargement := by
  have h := (Small.denseDeg.compFP asRat_fp).add (.const 1)
  change Small (fun x => 2 * (deg (asRat x)+1)^2)
  simp only [sq]
  exact (Small.const 2).mul (h.mul h)

theorem outer_fp : FP outer := by
  apply (Small.emit.add (.const 1)).powTwo.toRat.congr
  simp [outer]

private abbrev Level := ℚ × List Point

private def nextLevel (t : List ℤ × Level) : Level :=
  let s := t.2.1 / 2
  (s,(t.2.2.flatMap (children s)).filter (fun c => keep t.1 c s))

private theorem nextLevel_fp : FP nextLevel := by
  have hs := (FP.id (A := List ℤ × Level)).snd.fst.qdiv (.const 2)
  have hc := (children_fp.comp ((hs.comp (FP.id (A := (List ℤ × Level) × Point)).fst).pair
    FP.id.snd)).flatMap.comp FP.id.snd.snd.attachInput
  have he : FP (fun t : List ℤ × Level => t.2.2.flatMap (children (t.2.1 / 2))) := by
    apply hc.congr
    simp [List.flatMap_map]
  exact hs.pair (he.filterWith (keep_fp.comp (FP.id.fst.fst.pair
    (FP.id.snd.pair (hs.comp FP.id.fst)))))

private def level (a : List ℤ) (k : ℕ) : Level :=
  (halfWidth (outer a) k,boxes (keep a) (outer a) k)

private theorem level_zero : FP (fun a => level a 0) := by
  have h := (FP.const (A := List ℤ) ([(0,0)] : List Point)).filterWith
    (keep_fp.comp (FP.id.fst.pair (FP.id.snd.pair (outer_fp.comp FP.id.fst))))
  apply (outer_fp.pair h).congr
  intro x
  simp only [level,boxes,halfWidth_zero]

private theorem level_bits {a : List ℤ}
    (hs : ((intPoly a).map (algebraMap ℤ ℂ)).Separable) (k m n : ℕ)
    (hm : (intPoly a).natDegree * (2 * enlargement a + 1)^2 ≤ m)
    (hn : bits (outer a) + k ≤ n) :
    bits (level a k) ≤ 2*n+4 + m * (2*n+4 + (2*n+4) + 1) := by
  have aux (x : ℚ) (hx : Subdivision.Fits (outer a) k x) : bits x ≤ 2*n+4 :=
    bits_sized (x := x) (B := n)
      ⟨hx.1.trans ((Nat.add_le_add_right (sized_bits _).1 _).trans hn),
       hx.2.trans ((Nat.add_le_add_right (sized_bits _).2 _).trans hn)⟩
  rw [level,bits_pair]
  refine Nat.add_le_add (aux _ (halfWidth_fits _ _)) ?_
  apply le_trans _ (Nat.mul_le_mul_right _ ((boxes_bound hs k).trans hm))
  apply list_bits_bound
  intro x hx
  rw [boxes_eq_filter] at hx
  obtain ⟨h₁,h₂,_⟩ := candidates_fits (List.mem_filter.mp hx).1
  exact Nat.add_le_add (aux _ h₁) (aux _ h₂)

variable [HasFuel A] {a : A → List ℤ} {b : A → ℕ}

theorem FP.boxesAt (ha : FP a) (hb : Small b)
    (hs : ∀ x, ((intPoly (a x)).map (algebraMap ℤ ℂ)).Separable) :
    FP (fun x => boxes (keep (a x)) (outer (a x)) (b x)) := by
  have ht := ((Small.const 2).mul (Small.enlarge.compFP ha)).add (.const 1)
  have hm := (Small.denseDeg.compFP (asRat_fp.comp ha)).mul (ht.mul ht)
  obtain ⟨p,hp⟩ := hb.bound
  obtain ⟨q,hq⟩ := (outer_fp.comp ha).output
  obtain ⟨r,hr⟩ := hm.bound
  let step := fun t : A × Level => nextLevel (a t.1,t.2)
  have hf : FP step := nextLevel_fp.comp ((ha.comp FP.id.fst).pair FP.id.snd)
  have he (x : A) (k : ℕ) :
      (fun v => step (x,v))^[k] (level (a x) 0) = level (a x) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      simp only [step,level,nextLevel,boxes,halfWidth_succ]
  let w := C 2*(q+p)+C 4
  apply (hb.fp.iterate (level_zero.comp ha) hf p (w+r*(w+w+1)) hp ?_).snd.congr
    (fun x => congrArg Prod.snd (he x _))
  intro x k hk
  rw [he]
  simp only [w,eval_add,eval_mul,eval_C,eval_one]
  apply level_bits (hs x) k _ _ _ (Nat.add_le_add (hq x) (hk.trans (hp x)))
  simpa only [deg_asRat,sq] using hr x

theorem FP.poleSamples (ha : FP a) (hb : Small b)
    (hs : ∀ x, ((intPoly (a x)).map (algebraMap ℤ ℂ)).Separable) :
    FP (fun x => samples (a x) (b x)) := by
  have he := Small.emit.compFP ha
  have ht : Small (fun x => accuracy (a x) (b x)) :=
    hb.maximum (((Small.denseDeg.compFP (asRat_fp.comp ha)).sigma he).add (.const 2))
  have hr : FP (fun x => tolerance (a x) (b x)) := by
    apply ((FP.const 1).qdiv ht.powTwo.toRat).congr
    simp [tolerance]
  have hd : Small (fun x => depth (a x) (b x)) :=
    ((he.add (.const 1)).add (Small.enlarge.compFP ha)).add ht
  exact cluster_fp.comp (hr.pair (ha.boxesAt hd hs))

end PlanarHgas.BitModel
