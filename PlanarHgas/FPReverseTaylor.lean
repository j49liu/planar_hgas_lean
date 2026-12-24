import PlanarHgas.FPAlgReduction
import PlanarHgas.FPPrecision
import PlanarHgas.TaylorSeries

/-! Polynomial bit bounds for the Taylor test. The real and imaginary
parts share one clearing multiplier throughout the Horner recurrence. -/
namespace PlanarHgas.BitModel

open DenseRat Subdivision Polynomial
open private mass_scale from PlanarHgas.AlgHeight

section
variable {A B : Type} [Width A] [Width B] {f : A → B} {n : B → ℕ}

theorem Small.compFP (hn : Small n) (hf : FP f) : Small (fun x => n (f x)) := by
  obtain ⟨p,hp⟩ := hn.bound
  obtain ⟨q,hq⟩ := hf.output
  exact ⟨hn.fp.comp hf,p.comp q,fun x => by
    rw [eval_comp]; exact (hp _).trans (poly_mono _ (hq x))⟩

theorem Small.cap {g k : A → ℕ} (hg : FP g) (hk : Small k) :
    Small (fun x => min (g x) (k x)) := by
  obtain ⟨p,hp⟩ := hk.bound
  exact ⟨hg.nmin hk.fp,p,fun x => (min_le_right ..).trans (hp x)⟩

theorem Small.denseDeg : Small deg :=
  ⟨deg_fp,X,fun x => by rw [eval_X]; exact (deg_le_length _).trans (length_le _)⟩

theorem Small.emit : Small Slp.Emit.bits :=
  ⟨emitBits_fp,X,fun x => by rw [eval_X]; exact emitBits_bound x⟩

theorem Small.rangeList [HasFuel B] (hn : Small n) : FP (fun x => List.range (n x)) := by
  obtain ⟨p,hp⟩ := hn.bound
  exact hn.fp.range p hp

theorem FP.qsquare {g : A → ℚ} (hg : FP g) : FP (fun x => (g x)^2) :=
  (hg.qmul hg).congr (by simp [sq])

theorem FP.qpow [HasFuel A] {g : A → ℚ} {k : A → ℕ} (hg : FP g) (hk : Small k) :
    FP (fun x => (g x)^(k x)) := by
  obtain ⟨p,hp⟩ := hk.bound
  obtain ⟨q,hq⟩ := hg.output
  let step := fun t : A × ℚ => t.2 * g t.1
  have hs : FP step := FP.id.snd.qmul (hg.comp FP.id.fst)
  have he (x : A) (i : ℕ) : (fun y => step (x,y))^[i] 1 = (g x)^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih,pow_succ]
  apply (hk.fp.iterate (.const 1) hs p (C 2*(q*p+1)+C 4) hp ?_).congr (fun x => he x _)
  intro x i hi
  rw [he,eval_add,eval_mul,eval_C,eval_add,eval_mul,eval_one,eval_C]
  exact bits_sized ((((sized_bits _).mono (hq x)).pow i).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hi.trans (hp x))) _))

theorem FP.anyTrue : FP (fun xs : List Bool => xs.any _root_.id) := by
  have hf : FP (fun t : Bool × Bool => t.1 || t.2) := FP.id.fst.or FP.id.snd
  have hh := FP.foldr (z := false) (f := fun a b => a || b) hf 1
    (by intro x; simp)
  apply hh.congr
  intro xs
  induction xs <;> simp_all

theorem FP.anyWith {v : A → List B} {g : A × B → Bool} (hv : FP v) (hg : FP g) :
    FP (fun x => (v x).any (fun b => g (x,b))) := by
  apply (FP.anyTrue.comp (hv.mapWith hg)).congr
  simp

end

open DenseRat.Height

private theorem shift_bound {k m : ℕ} {a : ℚ} {c : Point} {b : Series}
    (ha : Height.Small k a) (hx : Height.Small k c.1) (hy : Height.Small k c.2)
    (hb : PairBound m b) : PairBound (k+k+k+m+1+1) (shiftStep c a b) := by
  obtain ⟨d,hd,hd',hu,hv⟩ := hb
  let e := a.den*c.1.den*c.2.den
  have he : e ≤ 2^(k+k+k) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul ha.den hx.den) hy.den
  have hc {x : ℚ} {u : Coefs} (hx : Height.Small k x) (hdx : x.den ∣ e)
      (h : Bound d m u) : Bound (e*d) (k+k+k+m) (scale x u) := by
    refine ⟨by simp [scale]; have := h.len; omega,?_,h.den.scale hdx⟩
    rw [mass_scale,pow_add]
    exact mul_le_mul (hx.mono (show k ≤ k+k+k by omega)).norm h.norm (mass_nonneg _) (by positivity)
  have hs {x : ℚ} {u : Coefs} (hx : Height.Small k x) (hdx : x.den ∣ e)
      (h : Bound d m u) : Bound (e*d) (k+k+k+m+1) (x::u) := by
    have ht := h.mono (dvd_mul_left d e) (Nat.le_add_left m (k+k+k))
    refine ⟨Nat.succ_le_succ ht.len,?_,ht.den.cons (hdx.trans (dvd_mul_right ..))⟩
    rw [mass,pow_succ,mul_two]
    exact add_le_add (hx.mono (by omega)).norm ht.norm
  have hx' : c.1.den ∣ e := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hy' : c.2.den ∣ e := dvd_mul_left ..
  have hz : Height.Small k 0 := ⟨by simp,by simp; exact Nat.one_le_pow _ _ (by decide)⟩
  refine ⟨e*d,by unfold e; positivity,?_,
    (hs ha (dvd_mul_of_dvd_left (dvd_mul_right ..) _) hu).add
      ((hc hx hx' hu).sub (hc hy hy' hv)),
    (hs hz (by simp) hv).add ((hc hy hy' hu).add (hc hx hx' hv))⟩
  exact (pair_den he hd').trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

private theorem expansion_bound (c : Point) (u : Coefs) {k : ℕ} (h : bits (c,u) ≤ k) :
    PairBound ((k+k+k+1+1)*u.length) (expansion c u) := by
  induction u with
  | nil =>
    rw [expansion,List.length_nil,mul_zero]
    exact ⟨1,by decide,by decide,.nil ..,.nil ..⟩
  | cons a u ih =>
    rw [bits_pair,bits_pair,bits_cons] at h
    specialize ih (by rw [bits_pair,bits_pair]; omega)
    rw [expansion,List.length_cons,Nat.mul_succ]
    have aux (x : ℚ) (hx : bits x ≤ k) := Height.Small.of_sized ((sized_bits x).mono hx)
    exact (shift_bound (aux a (by omega)) (aux c.1 (by omega)) (aux c.2 (by omega)) ih).mono
      (by omega)

theorem expansion_fp : FP (fun t : Point × Coefs => expansion t.1 t.2) := by
  let step := fun t : (Point × Coefs) × ℚ × Series => shiftStep t.1.1 t.2.1 t.2.2
  have hx := (FP.id (A := (Point × Coefs) × ℚ × Series)).fst.fst.fst
  have hy := (FP.id (A := (Point × Coefs) × ℚ × Series)).fst.fst.snd
  have hu := (FP.id (A := (Point × Coefs) × ℚ × Series)).snd.snd.fst
  have hv := (FP.id (A := (Point × Coefs) × ℚ × Series)).snd.snd.snd
  have hs : FP step :=
    (add_fp.comp ((FP.id.snd.fst.cons hu).pair (sub_fp.comp
      ((scale_fp.comp (hx.pair hu)).pair (scale_fp.comp (hy.pair hv)))))).pair
    (add_fp.comp (((FP.const 0).cons hv).pair (add_fp.comp
      ((scale_fp.comp (hy.pair hu)).pair (scale_fp.comp (hx.pair hv))))))
  have he (t : Point × Coefs) (s : Coefs) : fold step t ([],[]) s = expansion t.1 s := by
    induction s with
    | nil => rfl
    | cons a s ih => exact congrArg (shiftStep t.1 a) ih
  apply (FP.reduce FP.id.snd (.const ([],[])) hs
    (FractionFP.output ((X+X+X+1+1)*X)) ?_).congr (fun t => he t _)
  intro t s hs'
  rw [he]
  have h : bits (t.1,s) ≤ bits t := Nat.add_le_add_left (bits_suffix hs') _
  apply FractionFP.bits_le
  simp only [eval_mul,eval_add,eval_one,eval_X]
  exact (expansion_bound _ _ h).mono (Nat.mul_le_mul_left _
    ((length_le s).trans ((Nat.le_add_left ..).trans h)))

theorem norm2_fp : FP norm2 := FP.id.fst.qsquare.qadd FP.id.snd.qsquare

theorem term_fp : FP (fun t : Series × ℕ => term t.1 t.2) :=
  ((FP.id.fst.fst.getElem? FP.id.snd).getD (.const 0)).pair
    ((FP.id.fst.snd.getElem? FP.id.snd).getD (.const 0))

abbrev TestArg := List ℤ × Point × ℚ

theorem keep_fp : FP (fun t : TestArg => keep t.1 t.2.1 t.2.2) := by
  have hn := Small.denseDeg.compFP (asRat_fp.comp (FP.id (A := TestArg)).fst)
  have hb := expansion_fp.comp ((FP.id (A := TestArg)).snd.fst.pair (asRat_fp.comp FP.id.fst))
  have hi := (Small.cap (FP.id (A := TestArg × ℕ)).snd (hn.compFP FP.id.fst)).add (.const 1)
  have h₀ := norm2_fp.comp (term_fp.comp ((hb.comp (FP.id (A := TestArg × ℕ)).fst).pair (.const 0)))
  have hᵢ := norm2_fp.comp (term_fp.comp ((hb.comp (FP.id (A := TestArg × ℕ)).fst).pair hi.fp))
  have hr := ((FP.const 2).qmul FP.id.fst.snd.snd).qpow hi
  have ht := h₀.qle (((hn.fp.comp FP.id.fst).toRat.qsquare).qmul (hᵢ.qmul hr.qsquare))
  apply (hn.rangeList.anyWith ht).congr
  intro t
  unfold keep
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi'
  simp only [min_eq_left (List.mem_range.mp hi').le]

end PlanarHgas.BitModel
