import PlanarHgas.FPReversePowers
import PlanarHgas.FPReverseBoxes
import PlanarHgas.ResidueHeight

/-! A bit-costed implementation of Newton's identities. Every intermediate
coefficient list is a prefix of the final descending list. This permits the
algebraic bound on the final slots to control every iteration. -/
namespace PlanarHgas.BitModel
open DenseRat Polynomial Subdivision
open private nextVieta descending descending_length from PlanarHgas.DenseVieta

private theorem nextVieta_range (p : ℕ → ℚ) (v : Coefs) (n : ℕ) :
    nextVieta p v n =
      -(∑ i ∈ Finset.range n, v[i]?.getD 0 * p (n-i)) / n := by
  rw [nextVieta,Finset.sum_filter,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [lt_self_iff_false,if_false,add_zero]
  congr 2
  exact Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))

private theorem descending_bits (p : ℕ → ℚ) {i k : ℕ} (hi : i ≤ k) :
    bits (descending p i) ≤ bits (vietaList p k) := by
  rw [vietaList,bits_reverse]
  induction hi with
  | refl => exact le_rfl
  | step _ ih =>
    rw [descending,bits_append]
    exact ih.trans (Nat.le_add_right ..)

variable {A : Type} [Width A] {f : A → ℕ → ℚ}

private theorem TermFP.update (hf : TermFP f) [HasFuel A] :
    FP (fun t : A × Coefs => t.2 ++ [nextVieta (f t.1) t.2 t.2.length]) := by
  have hn : Small (fun t : A × Coefs => t.2.length) :=
    ⟨FP.id.snd.length,X,fun t => by rw [eval_X]; exact (length_le _).trans (Nat.le_add_left ..)⟩
  have ht : FP (fun t : A × Coefs =>
      ∑ i ∈ Finset.range t.2.length, t.2[i]?.getD 0 * f t.1 (t.2.length-i)) := by
    apply hn.sumRange
    have hk := hn.compFP (FP.id (A := (A × Coefs) × ℕ)).fst
    have hi := Small.cap FP.id.snd hk
    exact ((FP.id.fst.snd.getElem? hi.fp).getD (.const 0)).qmul (hf FP.id.fst.fst (hk.sub hi))
  simp only [nextVieta_range]
  exact FP.id.snd.append ((ht.qneg.qdiv hn.fp.toRat).cons (.const []))

theorem TermFP.vieta [HasFuel A] (hf : TermFP f) {n : A → ℕ} (hn : Small n)
    (b : ℕ[X]) (hb : ∀ x, bits (vietaList (f x) (n x)) ≤ b.eval (bits x)) :
    FP (fun x => vietaList (f x) (n x)) := by
  obtain ⟨p,hp⟩ := hn.bound
  let step := fun t : A × Coefs => t.2 ++ [nextVieta (f t.1) t.2 t.2.length]
  have he (x : A) (k : ℕ) : (fun y => step (x,y))^[k] [1] = descending (f x) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      simp only [step,descending_length,descending]
  apply (hn.fp.iterate (.const [1]) (show FP step from hf.update) p b hp ?_).reverse.congr
    (fun x => congrArg List.reverse (he x _))
  intro x k hk
  rw [he]
  exact (descending_bits _ hk).trans (hb x)

private theorem slot_width {u : Coefs} {m b : ℕ} (hu : SlotBounds u m b b) :
    bits u ≤ u.length * (2*(b+1)+4+1) := by
  apply list_bits_bound
  intro q hq
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hq
  have h := hu i
  simp only [List.getElem?_eq_getElem hi,he,Option.getD_some] at h
  apply bits_sized (B := b+1)
  have h₁ := h.1
  rw [← Int.natCast_natAbs] at h₁
  exact ⟨(Nat.size_le_size (show q.num.natAbs ≤ 2^b by exact_mod_cast h₁)).trans_eq
    Nat.size_pow,(Nat.size_le_size h.2.1).trans_eq Nat.size_pow⟩

variable [HasFuel A] {a d : A → List ℤ}

omit [HasFuel A] in
private theorem Small.slotBits {n t : A → ℕ} (hn : Small n) (ht : Small t) :
    Small (fun x => residueSlotBits (n x) (t x)) := by
  have h := hn.add (.const 1)
  have hc : Small (fun x => (n x+1)^3) := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (h.mul h).mul h
  have hb := (hc.mul ((ht.add ht).add (.const 2))).add (.const 1)
  simp only [residueSlotBits,Newton.differenceBits,sq]
  exact (hn.mul hn).mul (hb.add (.const 1))

theorem FP.residueMonic (ha : FP a) (hd : FP d)
    (hv : ∀ x, (DenseRat.pair (a x,d x)).valid)
    (hs : ∀ x, ((intPoly (d x)).map (algebraMap ℤ ℂ)).Separable) :
    FP (fun x => DenseRat.residueMonic (a x) (d x)) := by
  have hd' := asRat_fp.comp hd
  have hr := (asRat_fp.comp ha).residueRep hd' (fun x =>
    (Polynomial.separable_map (algebraMap ℝ ℂ)).mp (by rw [complex_asRat]; exact hs x))
  let f := fun x => DenseRat.residuePower (asRat (d x))
    (DenseRat.residueRep (asRat (a x)) (asRat (d x)))
  have hf : TermFP (fun x => differencePower (f x)) :=
    TermFP.differences (f := f) (hd'.residuePowers hr)
  have hn := Small.denseDeg.compFP hd'
  have hn' : Small (fun x => (deg (asRat (d x)))^2) := by
    simp only [sq]; exact hn.mul hn
  let τ := fun x => Slp.Emit.bits (a x) + Slp.Emit.bits (d x)
  have ht : Small τ := (Small.emit.compFP ha).add (Small.emit.compFP hd)
  have hb := hn.slotBits ht
  obtain ⟨p,hp⟩ := ((hn'.add (.const 1)).mul
    ((((Small.const 2).mul (hb.add (.const 1))).add (.const 4)).add (.const 1))).bound
  have he (u v : List ℤ) : DenseRat.residueMonic u v =
      vietaList (differencePower (DenseRat.residuePower (asRat v)
        (DenseRat.residueRep (asRat u) (asRat v)))) ((deg (asRat v))^2) := by
    simp only [DenseRat.residueMonic,lookupPower_eq]
  apply (TermFP.vieta (f := fun x => differencePower (f x)) hf hn' p ?_).congr
    (fun x => (he _ _).symm)
  intro x
  rw [← he]
  have bound (u : List ℤ) (hu : Slp.Emit.bits u ≤ τ x) (i : ℕ) :
      |(intPoly u).coeff i| ≤ (2 : ℤ)^(τ x) :=
    (Slp.Emit.bits_bound u i).trans (pow_le_pow_right₀ (by decide) hu)
  have h := slot_width (residueMonic_slots (hv x) (hs x)
    (bound _ (Nat.le_add_right ..)) (bound _ (Nat.le_add_left ..)))
  have hl (u v : List ℤ) :
      (DenseRat.residueMonic u v).length = (deg (asRat v))^2+1 := by
    rw [he,vietaList_length]
  rw [hl,← deg_asRat] at h
  exact h.trans (hp x)

theorem FP.residueList (ha : FP a) (hd : FP d)
    (hv : ∀ x, (DenseRat.pair (a x,d x)).valid)
    (hs : ∀ x, ((intPoly (d x)).map (algebraMap ℤ ℂ)).Separable) :
    FP (fun x => DenseRat.residueList (a x) (d x)) := by
  have hh : FP (fun u : Coefs => DenseRat.clear (common u) u) :=
    clear_fp.comp (common_fp.pair FP.id)
  apply (hh.comp (ha.residueMonic hd hv hs)).congr
  intro x
  rw [DenseRat.residueList]

end PlanarHgas.BitModel
