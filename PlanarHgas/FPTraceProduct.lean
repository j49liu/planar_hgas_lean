import PlanarHgas.FPTraceWeights
import PlanarHgas.ProductHeight

/-!
# Product labels for the trace rows

The exponent is supplied as a polynomially bounded count. When either
polynomial has degree zero, the product list has one slot. This includes
the zero polynomial and keeps the program total on malformed labels.
-/

namespace PlanarHgas.BitModel
open DenseRat Polynomial
open private slot_width from PlanarHgas.FPReverseVieta

variable {A : Type} [Width A] [HasFuel A] {s t : A → Summand}
  {a b : A → List ℤ} {k : A → ℕ}

theorem FP.rootPower {p : A → Coefs} (hp : FP p) (hk : Small k) :
    FP (fun x => DenseRat.rootPower (p x) (k x)) := by
  obtain ⟨r,hr⟩ := hk.bound
  have h := rem_fp.comp ((hk.fp.shift (deriv_fp.comp hp) r hr).pair hp)
  exact ((h.getElem? ((deg_fp.comp hp).nsub (.const 1))).getD (.const 0)).qdiv (lc_fp.comp hp)

omit [HasFuel A] in
private theorem products_term {u v : A → Coefs} (hu : FP u) (hv : FP v) (hk : Small k) :
    TermFP (fun x j => rootPower (u x) j * rootPower (v x) (k x*j)) := by
  intro B _ _ g j hg hj
  exact ((hu.comp hg).rootPower hj).qmul ((hv.comp hg).rootPower ((hk.compFP hg).mul hj))

private def tracePairCount (u v : List ℤ) :=
  deg (asRat (simpleList u)) * deg (asRat (simpleList v))

private theorem product_width (u v : List ℤ) (j : ℕ) :
    let n := deg (asRat u) * deg (asRat v)
    let τ := Slp.Emit.bits u + Slp.Emit.bits v
    bits (productMonic u v j) ≤ (tracePairCount u v + 1) * (2*(productSlotBits n j τ+1)+4+1) := by
  intro n τ
  have hlen : (productMonic u v j).length = tracePairCount u v + 1 := by
    simp only [productMonic,vietaList_length,tracePairCount]
  by_cases h : tracePairCount u v = 0
  · have hp : productMonic u v j = [1] := by
      unfold tracePairCount at h
      simp only [productMonic,h]
      rfl
    rw [hp,h]
    have he : bits ([1]:Coefs) = 7 := by decide
    rw [he]
    omega
  have hle : tracePairCount u v ≤ (intPoly u).natDegree * (intPoly v).natDegree := by
    rw [tracePairCount,deg_asRat,deg_asRat]
    exact Nat.mul_le_mul (simpleList_degree _) (simpleList_degree _)
  have hne := ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero h) hle)
  have ha : intPoly u ≠ 0 := fun he => hne (by simp [he])
  have hb : intPoly v ≠ 0 := fun he => hne (by simp [he])
  have hbound (c : List ℤ) (hc : Slp.Emit.bits c ≤ τ) (i : ℕ) :
      |(intPoly c).coeff i| ≤ (2 : ℤ)^τ :=
    (Slp.Emit.bits_bound c i).trans (pow_le_pow_right₀ (by decide) hc)
  have hm := slot_width (productMonic_slots j ha hb
    (hbound u (Nat.le_add_right ..)) (hbound v (Nat.le_add_left ..)))
  rw [hlen,← deg_asRat,← deg_asRat] at hm
  exact hm

theorem FP.productMonic (ha : FP a) (hb : FP b) (hk : Small k) :
    FP (fun x => DenseRat.productMonic (a x) (b x) (k x)) := by
  have hu := asRat_fp.comp (simpleList_fp.comp ha)
  have hv := asRat_fp.comp (simpleList_fp.comp hb)
  have hn := (Small.denseDeg.compFP hu).mul (Small.denseDeg.compFP hv)
  have hm := (Small.denseDeg.compFP (asRat_fp.comp ha)).mul
    (Small.denseDeg.compFP (asRat_fp.comp hb))
  have ht := (Small.emit.compFP ha).add (Small.emit.compFP hb)
  have hf := (ht.add ht).add (.const 1)
  have hs := hm.mul ((hf.add (hf.mul hk)).add (.const 1))
  obtain ⟨p,hp⟩ := ((hn.add (.const 1)).mul
    ((((Small.const 2).mul (hs.add (.const 1))).add (.const 4)).add (.const 1))).bound
  let f := fun x j => DenseRat.rootPower (asRat (simpleList (a x))) j *
    DenseRat.rootPower (asRat (simpleList (b x))) (k x*j)
  have he (x : A) : DenseRat.productMonic (a x) (b x) (k x) =
      vietaList (f x) (tracePairCount (a x) (b x)) := by
    simp only [DenseRat.productMonic,lookupPower_eq,f,tracePairCount]
  apply (TermFP.vieta (f := f) (products_term hu hv hk) hn p ?_).congr
    (fun x => (he x).symm)
  intro x
  change bits (vietaList (f x) (tracePairCount (a x) (b x))) ≤ _
  rw [← he]
  exact (product_width _ _ _).trans (hp x)

theorem FP.productList (ha : FP a) (hb : FP b) (hk : Small k) :
    FP (fun x => DenseRat.productList (a x) (b x) (k x)) := by
  have hh : FP (fun u : Coefs => DenseRat.clear (common u) u) :=
    clear_fp.comp (common_fp.pair FP.id)
  apply (hh.comp (ha.productMonic hb hk)).congr
  intro x
  rw [DenseRat.productList]

theorem FP.intervalForProduct (hs : FP s) (ht : FP t) (hk : Small k) (ha : FP a) :
    FP (fun x => DenseRat.intervalForProduct (s x) (t x) (k x) (a x)) := by
  have hb := Small.sepBits.compFP ha
  have he := ((FP.const 1).qdiv hb.qtwo).qdiv (.const 2)
  have hc := hs.pairMid ht hk hb
  exact (FP.const 1).pair ((simpleList_fp.comp ha).pair ((hc.qsub he).pair (hc.qadd he)))

theorem FP.productLabel (hs : FP s) (ht : FP t) (hk : Small k) :
    FP (fun x => DenseRat.productLabel (s x) (t x) (k x)) :=
  hs.intervalForProduct ht hk (hs.snd.fst.productList ht.snd.fst hk)

end PlanarHgas.BitModel
