import PlanarHgas.FPReverseVieta
import PlanarHgas.FPForward
import PlanarHgas.BitReverse

/-!
# From INTSIGN to ALGSUM in polynomial bit cost

The Hermite branch is guarded by the validity test. It supplies a separable
denominator, as required for the box-packing and residue height estimates.
For the cost argument the guarded input defaults to the fraction 0/1.
The resulting total program implements the original all-word reduction.
-/

namespace PlanarHgas.BitModel

open DenseRat Subdivision Polynomial BitWords

theorem Small.sepBits : Small DenseRat.sepBits :=
  (Small.denseDeg.compFP (asRat_fp.comp simpleList_fp)).sigma
    (Small.emit.compFP simpleList_fp)

theorem approxIm_fp : FP (fun t : Lists × Point => approxIm t.1.1 t.1.2 t.2) := by
  have hc := (FP.id (A := Lists × Point)).snd
  have hu := term_fp.comp ((expansion_fp.comp (hc.pair
    (asRat_fp.comp FP.id.fst.fst))).pair (.const 0))
  have hv := term_fp.comp ((expansion_fp.comp (hc.pair
    (asRat_fp.comp FP.id.fst.snd))).pair (.const 1))
  have h := norm2_fp.comp hv
  exact ((hu.snd.qmul hv.fst).qdiv h).qsub ((hu.fst.qmul hv.snd).qdiv h)

private theorem upperTerms_eq (f : Point → Summand) (l : List Point) :
    (l.filter (fun c => decide (0 < c.2))).map f = upperTerms f l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    by_cases h : 0 < c.2 <;> simp [upperTerms,h,ih]

section
variable {A : Type} [Width A] {a d : A → List ℤ}

theorem Small.polePrecision (ha : FP a) (hd : FP d)
    (hr : FP (fun x => DenseRat.residueList (a x) (d x))) :
    Small (fun x => precision (a x) (d x)) := by
  have hn := Small.denseDeg.compFP (asRat_fp.comp hd)
  have ht := Small.emit.compFP hd
  have hu := Small.emit.compFP ha
  have hs := hn.sigma ht
  have hb := (hn.add ((ht.add hu).add ((Small.const 2).mul hn))).add
    ((ht.add (.const 2)).mul hn)
  exact ((((hs.add (Small.sepBits.compFP hr)).add
    ((Small.const 2).mul (hs.mul (hn.sub (.const 1))))).add
      ((Small.const 2).mul hb)).add (.const 5))

variable [HasFuel A]

private theorem Small.ratTwoPow {n : A → ℕ} (h : Small n) :
    FP (fun x => (2:ℚ)^(n x)) := by
  apply h.powTwo.toRat.congr
  simp

theorem FP.residueTerms (ha : FP a) (hd : FP d)
    (hr : FP (fun x => DenseRat.residueList (a x) (d x))) :
    FP (fun t : A × Point => residueTerm (a t.1) (d t.1) t.2) := by
  have hi := approxIm_fp.comp (((ha.pair hd).comp FP.id.fst).pair FP.id.snd)
  have hw : FP (fun x => (1 / (2:ℚ)^sepBits (DenseRat.residueList (a x) (d x)))/2) := by
    exact ((FP.const 1).qdiv (Small.sepBits.compFP hr).ratTwoPow).qdiv (.const 2)
  have h := hw.comp (FP.id (A := A × Point)).fst
  have hb := simpleList_fp.comp (hr.comp (FP.id (A := A × Point)).fst)
  exact (FP.const 1).pair (hb.pair ((hi.qsub h).pair (hi.qadd h)))

theorem FP.simpleTerms (ha : FP a) (hd : FP d)
    (hv : ∀ x, (DenseRat.pair (a x,d x)).valid)
    (hs : ∀ x, ((intPoly (d x)).map (algebraMap ℤ ℂ)).Separable) :
    FP (fun x => Subdivision.simpleTerms (a x) (d x)) := by
  have hr := ha.residueList hd hv hs
  have hl := hd.poleSamples (Small.polePrecision ha hd hr) hs
  have hc := ((FP.const (A := Point) 0).qlt FP.id.snd).filter.comp hl
  apply (hc.mapWith (ha.residueTerms hd hr)).congr
  intro x
  exact upperTerms_eq (residueTerm (a x) (d x)) _

end

private def guarded (t : Lists) : Lists :=
  if validPair t.1 t.2 then hermite t.1 t.2 else ([],[1])

private theorem guarded_spec (t : Lists) :
    (pair (guarded t)).valid ∧
      ((intPoly (guarded t).2).map (algebraMap ℤ ℂ)).Separable := by
  unfold guarded
  split
  · rename_i h
    have hh := hermite_spec t.1 t.2 ((validPair_spec _ _).mp h)
    exact ⟨hh.1,hh.2.2.1⟩
  · simp [pair,IntegralInput.valid,IntegralInput.den,intPoly,separable_one]

theorem integralTerms_fp : FP (fun t : Lists => integralTerms t.1 t.2) := by
  have hg : FP guarded := validPair_fp.cond Binary.hermite_fp (FP.const ([],[1]))
  have ht := hg.fst.simpleTerms hg.snd (fun x => (guarded_spec x).1)
    (fun x => (guarded_spec x).2)
  apply (validPair_fp.cond ht (.const [])).congr
  intro t
  unfold integralTerms guarded
  split <;> rfl

theorem integralToAlg_fp : FP integralToAlg := by
  have he := algBits_fp.comp ((FP.const 0).pair integralTerms_fp)
  apply (readPair_fp.option (.const (algBits 0 [])) (he.comp FP.id.snd)).congr
  intro w
  unfold integralToAlg
  cases readPair w with
  | none => rfl
  | some t => cases t; rfl

theorem gasToAlg_fp : FP gasToAlg := integralToAlg_fp.comp gasToIntegral_fp

theorem intsign_reduces_algsum : Reduces intsign algsum :=
  ⟨integralToAlg,integralToAlg_fp,integralToAlg_spec⟩

theorem hgas_reduces_algsum : Reduces hgas algsum :=
  ⟨gasToAlg,gasToAlg_fp,gasToAlg_spec⟩

theorem algsum_inP_iff_intsign : RunsInP algsum ↔ RunsInP intsign :=
  ⟨intsign_reduces_algsum.inP,algsum_reduces_intsign.inP⟩

theorem hgas_inP_iff_algsum : RunsInP hgas ↔ RunsInP algsum :=
  ⟨algsum_reduces_hgas.inP,hgas_reduces_algsum.inP⟩

end PlanarHgas.BitModel
