import PlanarHgas.FPTraceWeights

/-!
# Minimal-polynomial recovery on lists

The only lattice operation needed here is extraction of the coefficients
of the first reduced vector. Its clock is supplied in unary. The trial
for each degree computes both the coefficient norm and the norm of the
last coordinate before accepting a candidate.
-/

namespace PlanarHgas.BitModel
open DenseRat TraceTest Lattice Polynomial

def FirstCoefficients : Prop :=
  ∃ F : List ℤ × List Unit → List ℤ, FP F ∧
    ∀ {d : ℕ} (w : Fin (d+1) → ℤ) (b : ℕ),
      F (List.ofFn w,List.replicate b ()) = List.ofFn (decode (short (rows w) b))

private def codeLen (l : List ℤ × List ℤ) : ℚ :=
  (l.2.map (fun x : ℤ => (x:ℚ)^2)).sum +
    ((l.2.zipWith (fun x y : ℤ => (x:ℚ) * (y:ℚ)) l.1).sum)^2

private theorem codeLen_eq {d : ℕ} (w c : Fin (d+1) → ℤ) :
    codeLen (List.ofFn w,List.ofFn c) = sqLen (code w c) := by
  rw [sqLen_code,codeLen,List.map_ofFn,List.sum_ofFn,zip_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,Int.cast_sum,Int.cast_mul]

private theorem codeLen_fp : FP codeLen := by
  have hc := rationalSum_fp.comp ((FP.id (A := ℤ)).incl.qsquare.map.comp
    (FP.id (A := Lists)).snd)
  have hw := FP.zipWith (f := fun x y : ℤ => (x:ℚ)*(y:ℚ))
    (FP.id.fst.incl.qmul FP.id.snd.incl)
  exact hc.qadd (rationalSum_fp.comp (hw.comp (FP.id.snd.pair FP.id.fst))).qsquare

variable {A : Type} [Width A] {n τ t d b : A → ℕ} {s : A → Summand}

theorem Small.testBits (hn : Small n) (ht : Small t) :
    Small (fun x => TraceTest.testBits (n x) (t x)) :=
  (hn.add (.const 1)).add (((Small.const 2).mul (hn.add ht)).add (.const 1))

theorem Small.searchBits (hn : Small n) (hu : Small τ) (ht : Small t) :
    Small (fun x => TraceTest.searchBits (n x) (τ x) (t x)) := by
  have ha := (hu.add ((Small.const 2).mul hn)).mul hn
  have hb := ((hn.add ht).add ((hu.add (.const 1)).mul hn)).mul hn
  exact (ha.add hb).add ((hn.add ht).add (.const 2))

theorem FirstCoefficients.candidate_fp [HasFuel A] (h : FirstCoefficients)
    (hs : FP s) (hd : Small d) (hb : Small b) :
    FP (fun x => List.ofFn (candidate (s x) (d x) (b x))) := by
  obtain ⟨F,hF,he⟩ := h
  have hi := ((Small.const 2).mul (Small.weightBits hs hd hb)).add (.const 1)
  apply (hF.comp ((hs.weights hd hb).pair hi.unary)).congr
  intro x
  exact he _ _

theorem FirstCoefficients.trial_fp [HasFuel A] (h : FirstCoefficients)
    (hs : FP s) (hn : Small n) (hu : Small τ) (hd : Small d) :
    FP (fun x => trial (s x) (n x) (τ x) (d x)) := by
  have ht := hn.testBits (hu.add ((Small.const 2).mul hn))
  have hb := hn.searchBits hu ht
  have hc := h.candidate_fp hs hd hb
  have hl := codeLen_fp.comp ((hs.weights hd hb).pair hc)
  apply ((hl.qle ht.qtwo).cond hc.some (.const none)).congr
  intro x
  simp only [trial_eq,codeLen_eq,decide_eq_true_eq]

private def firstResult (l : List (Option (List ℤ))) : List ℤ :=
  l.foldr (fun a y => a.getD y) []

private theorem firstResult_fp : FP firstResult := by
  apply FP.foldr (f := fun (a : Option (List ℤ)) y => a.getD y) (z := [])
    (FP.id.fst.getD FP.id.snd) X
  intro xs
  rw [eval_X]
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases a <;> simp only [List.foldr_cons,bits_cons,bits_some,Option.getD_none,
      Option.getD_some] <;> omega

private theorem firstResult_eq (s : Summand) (n τ d k : ℕ) :
    firstResult ((List.range k).map fun j => trial s n τ (d+j)) = seekFrom s n τ d k := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero,seekFrom]
    change (trial s n τ d).getD (firstResult _) = _
    have he : (fun j => trial s n τ (d+j)) ∘ Nat.succ =
        (fun j => trial s n τ (d+1+j)) := by
      funext j
      simp [Function.comp_apply,add_assoc,add_comm 1]
    rw [he,ih]
    cases trial s n τ d <;> rfl

theorem FirstCoefficients.recover_fp (h : FirstCoefficients) : FP recover := by
  have hs := (FP.id (A := Summand)).snd.fst
  have hn := Small.denseDeg.compFP (asRat_fp.comp hs)
  have hu := Small.emit.compFP hs
  have hh := (FP.id (A := Summand × ℕ)).fst
  have hi := hn.compFP hh
  have hd := (Small.const 1).add (Small.cap FP.id.snd hi)
  have ht := h.trial_fp hh hi (hu.compFP hh) hd
  apply (firstResult_fp.comp (hn.rangeList.mapWith ht)).congr
  intro x
  unfold recover
  rw [← firstResult_eq]
  apply congrArg firstResult
  apply List.map_congr_left
  intro j hj
  simp only [min_eq_left (List.mem_range.mp hj).le]

theorem listMean_fp : FP listMean := by
  have hn := deg_fp.comp asRat_fp
  have hx := ((FP.id.getElem? (hn.nsub (.const 1))).getD (.const 0)).incl
  have hy := ((FP.id.getElem? hn).getD (.const 0)).incl
  exact hx.qneg.qdiv (hy.qmul hn.toRat)

end PlanarHgas.BitModel
