import PlanarHgas.FPAlgFold
import PlanarHgas.FPAlgDisk

/-!
# Polynomial-cost Möbius substitution

The degree controls the number of terms of the pullback and all powers
used in a term. An explicit cap on the index gives a polynomial-time
term program even on inputs outside its intended range.
-/
namespace PlanarHgas.BitModel

open DenseRat DenseRat.Mobius DenseRat.Height Polynomial

theorem gaussPlus_fp : FP (fun t : Gauss × Gauss => plus t.1 t.2) :=
  (add_fp.comp (FP.id.fst.fst.pair FP.id.snd.fst)).pair
    (add_fp.comp (FP.id.fst.snd.pair FP.id.snd.snd))

theorem gaussTimes_fp : FP (fun t : Gauss × Gauss => times t.1 t.2) := by
  have h₁ := (FP.id (A := Gauss × Gauss)).fst.fst
  have h₂ := (FP.id (A := Gauss × Gauss)).fst.snd
  exact (sub_fp.comp ((mul_fp.comp (h₁.pair FP.id.snd.fst)).pair
    (mul_fp.comp (h₂.pair FP.id.snd.snd)))).pair
      (add_fp.comp ((mul_fp.comp (h₁.pair FP.id.snd.snd)).pair
        (mul_fp.comp (h₂.pair FP.id.snd.fst))))

theorem gaussDot_fp : FP (fun t : Gauss × Gauss => dot t.1 t.2) :=
  add_fp.comp ((mul_fp.comp (FP.id.fst.fst.pair FP.id.snd.fst)).pair
    (mul_fp.comp (FP.id.fst.snd.pair FP.id.snd.snd)))

theorem gaussConst_fp : FP Mobius.const := (FP.id.cons (.const [])).pair (.const [])

theorem gaussLinear_fp : FP (fun t : ℚ × ℚ => linear t.1 t.2) :=
  ((FP.const 0).cons (FP.id.fst.cons (.const []))).pair (FP.id.snd.cons (.const []))

theorem gaussSum_fp : FP (fun l : List Gauss => l.foldl plus ([],[])) := by
  have h : FP (fun t : Fraction × List Fraction => t.2.foldr (fun x y => plus y x) t.1) :=
    FractionFP.fold_fp (op := fun x y => plus y x)
      (gaussPlus_fp.comp (FP.id.snd.pair FP.id.fst))
      (fun hx hy => (hy.plus hx).mono (by omega))
  apply (h.comp ((FP.const ([],[])).pair reverse_fp)).congr
  intro l
  rw [List.foldr_reverse]

variable {A : Type} [Width A] [HasFuel A] {n : A → ℕ} {z w : A → Gauss}

theorem FP.gaussPower (hz : FP z) (hn : FP n) (p : ℕ[X])
    (hp : ∀ x, n x ≤ p.eval (bits x)) : FP (fun x => power (z x) (n x)) := by
  obtain ⟨q,hq⟩ := hz.output
  let r := (FractionFP.budget X).comp q
  let step := fun t : A × Gauss => times t.2 (z t.1)
  have hs : FP step := gaussTimes_fp.comp (FP.id.snd.pair (hz.comp FP.id.fst))
  have he (a : A) (k : ℕ) :
      (fun y => step (a,y))^[k] (Mobius.const 1) = power (z a) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,power]
  apply (hn.iterate (.const (Mobius.const 1)) hs p
    (FractionFP.output ((r+1)*p+1)) hp ?_).congr (fun x => he x _)
  intro x j hj
  rw [he]
  apply FractionFP.bits_le
  rw [eval_add,eval_mul,eval_add,eval_one,eval_comp]
  exact ((FractionFP.bound (hq x)).power j).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hj.trans (hp x))) _)

private theorem sumTo_eq (f : ℕ → Gauss) (n : ℕ) :
    ((List.range n).map f).foldl plus ([],[]) = sumTo f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.foldl_append,ih,sumTo]
    rfl

theorem FP.gaussPull {a : A → Coefs} (ha : FP a) (hn : FP n) (hz : FP z) (hw : FP w)
    (p : ℕ[X]) (hp : ∀ x, n x ≤ p.eval (bits x)) :
    FP (fun x => pull (a x) (n x) (z x) (w x)) := by
  let k := fun t : A × ℕ => min t.2 (n t.1)
  have hk : FP k := FP.id.snd.nmin (hn.comp FP.id.fst)
  have hnp (t : A × ℕ) : n t.1 ≤ p.eval (bits t) :=
    (hp t.1).trans (poly_mono p (Nat.le_add_right ..))
  have hz' := (hz.comp FP.id.fst).gaussPower hk p (fun t => (min_le_right ..).trans (hnp t))
  have hw' := (hw.comp FP.id.fst).gaussPower ((hn.comp FP.id.fst).nsub hk) p
    (fun t => (Nat.sub_le ..).trans (hnp t))
  have hc := gaussConst_fp.comp (((ha.comp FP.id.fst).getElem? hk).getD (.const 0))
  have ht := gaussTimes_fp.comp ((gaussTimes_fp.comp (hc.pair hz')).pair hw')
  have hr := (hn.nadd (.const 1)).range (p+1)
    (fun x => by rw [eval_add,eval_one]; exact Nat.add_le_add_right (hp x) _)
  apply (gaussSum_fp.comp (hr.mapWith ht)).congr
  intro x
  rw [pull,← sumTo_eq]
  apply congrArg (fun l : List Gauss => l.foldl plus ([],[]))
  apply List.map_congr_left
  intro i hi
  have ht : i ≤ n x := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  simp only [k,min_eq_left ht]

theorem kernel_fp : FP (fun t : Coefs × ℚ × ℚ => kernel t.1 t.2.1 t.2.2) := by
  have ha := (FP.id (A := Coefs × ℚ × ℚ)).fst
  have hn := deg_fp.comp ha
  have hz := gaussLinear_fp.comp ((FP.id (A := Coefs × ℚ × ℚ)).snd.snd.pair FP.id.snd.fst)
  have hw := FP.const (A := Coefs × ℚ × ℚ) (linear 1 1)
  have hd (x : Coefs × ℚ × ℚ) : deg x.1 ≤ (X : ℕ[X]).eval (bits x) := by
    rw [eval_X]
    exact ((deg_le_length _).trans (length_le x.1)).trans (Nat.le_add_right ..)
  have hN := ((FP.const 0).cons (deriv_fp.comp ha)).gaussPull hn hz hw X hd
  have hM := gaussTimes_fp.comp ((ha.gaussPull hn hz hw X hd).pair
    (.const (power (linear 1 1) 2)))
  exact (gaussDot_fp.comp (hN.pair hM)).pair (gaussDot_fp.comp (hM.pair hM))

theorem rootFraction_fp :
    FP (fun t : LabelData => rootFraction t.1 t.2.1 t.2.2) := by
  have hc : FP (fun t : LabelData => (t.2.2-t.2.1)/2) :=
    (FP.id.snd.snd.qsub FP.id.snd.fst).qdiv (.const 2)
  have hk := kernel_fp.comp ((diskPoly_fp.comp FP.id.fst).pair FP.id.snd)
  apply (weighted_fp.comp (hc.pair hk)).congr
  intro t
  rw [rootFraction]

end PlanarHgas.BitModel
