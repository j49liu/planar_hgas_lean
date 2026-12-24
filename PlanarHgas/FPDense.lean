import PlanarHgas.FPPair
import PlanarHgas.HermiteBitModel

/-!
# Dense rational polynomials in the binary cost model

Each right fold has a bound on its accumulator at every suffix. For
multiplication this is a bound on every partial Horner product.
-/

namespace PlanarHgas.BitModel

open DenseRat DenseRat.Binary DenseRat.Elimination Subdivision Polynomial

abbrev Coefs := List ℚ

variable {a b : Coefs} {s n : ℕ}

theorem coefs_box (h : bits a ≤ n) : Box (n+1) a := by
  refine ⟨(length_le a).trans (by omega),Fits.of_mem (by omega) ?_⟩
  exact fun x hx => (sized_bits x).mono ((bits_mem hx).trans (by omega))

theorem coefs_bits (h : Box n a) : bits a ≤ n * (2*n+5) := by
  apply le_trans _ (Nat.mul_le_mul_right _ h.len)
  have hx := h.fit.mem
  clear h
  induction a with
  | nil => simp
  | cons x a ih =>
    have hu := bits_sized (hx x List.mem_cons_self)
    have hv := ih (fun _ hm => hx _ (List.mem_cons_of_mem _ hm))
    rw [bits_cons,List.length_cons,Nat.succ_mul]
    omega

noncomputable def coefsCost (p : ℕ[X]) : ℕ[X] := p*(C 2*p+C 5)

theorem coefs_le {p : ℕ[X]} (h : Box (p.eval n) a) :
    bits a ≤ (coefsCost p).eval n := by
  simpa [coefsCost] using coefs_bits h

noncomputable def growthPoly (p : ℕ[X]) : ℕ[X] := C 2*p+C 2+(1+p*(p+p+1))

theorem eval_growthPoly (p : ℕ[X]) (n : ℕ) : (growthPoly p).eval n = growth (p.eval n) := by
  simp [growthPoly,growth,mulBits]

private def trimStep (x : ℚ) (a : Coefs) :=
  (uncons a).elim (if x = 0 then [] else [x]) (fun _ => x::a)

theorem trim_fp : FP trim := by
  have hs : FP (fun t : ℚ × Coefs => trimStep t.1 t.2) := by
    have h : FP (fun t : ℚ × Coefs => if t.1 = 0 then [] else [t.1]) := by
      apply ((FP.id.fst.qeq (.const 0)).cond (.const []) (FP.id.fst.cons (.const []))).congr
      simp
    exact FP.id.snd.uncons.option h (FP.id.fst.fst.cons FP.id.fst.snd)
  have he (a : Coefs) : a.foldr trimStep [] = trim a := by
    induction a with
    | nil => rfl
    | cons x a ih =>
      rw [List.foldr_cons,ih,trim]
      cases trim a <;> rfl
  apply (FP.foldr (z := []) (f := trimStep) hs (coefsCost (X+1)) ?_).congr he
  intro a
  rw [he]
  apply coefs_le
  simpa using (coefs_box (le_refl (bits a))).trim

open private lead from PlanarHgas.DenseRat

private theorem lead_fp : FP lead := by
  let step := fun (x : ℚ) (s : ℕ × ℚ) => if s.2 = 0 then (0,x) else (s.1+1,s.2)
  have hs : FP (fun t : ℚ × ℕ × ℚ => step t.1 t.2) := by
    apply ((FP.id.snd.snd.qeq (.const 0)).cond ((FP.const 0).pair FP.id.fst)
      ((FP.id.snd.fst.nadd (.const 1)).pair FP.id.snd.snd)).congr
    simp [step]
  have he (a : Coefs) : a.foldr step (0,0) = lead a := by
    induction a with
    | nil => rfl
    | cons x a ih => rw [List.foldr_cons,ih,lead]
  apply (FP.foldr (z := (0,0)) (f := step) hs (C 3*X+C 8) ?_).congr he
  intro a
  rw [he,eval_add,eval_mul,eval_X,eval_C,eval_C]
  change bits (deg a,lc a) ≤ _
  rw [bits_pair,bits_nat]
  have h₁ := (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((deg_le_length a).trans (length_le a))
  have h₂ := bits_sized (coefs_box (le_refl (bits a))).lead
  omega

theorem deg_fp : FP deg := lead_fp.fst
theorem lc_fp : FP lc := lead_fp.snd

theorem scale_fp : FP (fun t : ℚ × Coefs => scale t.1 t.2) := by
  let step := fun t : (ℚ × Coefs) × ℚ × Coefs => t.1.1*t.2.1 :: t.2.2
  have he (t : ℚ × Coefs) (s : Coefs) : fold step t [] s = scale t.1 s := by
    induction s with
    | nil => rfl
    | cons x s ih => exact congrArg (List.cons (t.1*x)) ih
  have hs : FP step := (FP.id.fst.fst.qmul FP.id.snd.fst).cons FP.id.snd.snd
  apply (FP.reduce FP.id.snd (.const []) hs (coefsCost (X+(X+1))) ?_).congr (fun t => he t _)
  rintro ⟨x,a⟩ s hv
  rw [he]
  apply coefs_le
  simp only [eval_add,eval_X,eval_one]
  apply Box.scale
  · apply coefs_box
    exact (bits_suffix hv).trans (Nat.le_add_left ..)
  · exact (sized_bits x).mono (Nat.le_add_right ..)

theorem neg_fp : FP neg := scale_fp.comp ((FP.const (-1)).pair FP.id)

/-- A suffix of the first argument is aligned with the corresponding
suffix of the second by counting down the unprocessed prefix length. -/
private def addStep (t : (Coefs × Coefs) × ℚ × ℕ × Coefs) : ℕ × Coefs :=
  let i := t.2.2.1 - 1
  let x := t.2.1
  let c := (uncons (t.1.2.drop i)).elim x (fun z => x + z.1)
  (i,c::t.2.2.2)

private theorem addStep_fp : FP addStep := by
  have hi : FP (fun t : (Coefs × Coefs) × ℚ × ℕ × Coefs => t.2.2.1-1) :=
    FP.id.snd.snd.fst.nsub (.const 1)
  exact hi.pair (((FP.id.fst.snd.drop hi).uncons.option FP.id.snd.fst
    (FP.id.fst.snd.fst.qadd FP.id.snd.fst)).cons FP.id.snd.snd.snd)

private theorem addStep_eq (a b s : Coefs) (hl : s.length ≤ a.length) :
    fold addStep (a,b) (a.length,b.drop a.length) s =
      (a.length-s.length,add s (b.drop (a.length-s.length))) := by
  induction s with
  | nil => simp [fold,add]
  | cons x s ih =>
    rw [List.length_cons] at hl
    change addStep ((a,b),x,fold addStep (a,b) (a.length,b.drop a.length) s) = _
    rw [ih (by omega),addStep,List.length_cons]
    dsimp only
    have h : a.length-s.length = (a.length-(s.length+1))+1 := by omega
    rw [show a.length-s.length-1 = a.length-(s.length+1) by omega,h,
      List.drop_add_one_eq_tail_drop]
    cases b.drop (a.length-(s.length+1)) <;> cases s <;> rfl

theorem add_fp : FP (fun t : Coefs × Coefs => add t.1 t.2) := by
  have init : FP (fun t : Coefs × Coefs => (t.1.length,t.2.drop t.1.length)) :=
    FP.id.fst.length.pair (FP.id.snd.drop FP.id.fst.length)
  have hs : FP (fun t : Coefs × Coefs =>
      fold addStep t (t.1.length,t.2.drop t.1.length) t.1) := by
    apply FP.reduce FP.id.fst init addStep_fp (X+1+coefsCost ((X+1)+(X+1)+1))
    rintro ⟨a,b⟩ s hv
    rw [addStep_eq _ _ _ hv.length_le,bits_pair,eval_add]
    apply Nat.add_le_add
    · rw [bits_nat,eval_add,eval_one,eval_X,bits_pair]
      dsimp only
      have h := Nat.size_le.mpr (Nat.lt_two_pow_self (n := a.length-s.length))
      have := length_le a
      omega
    · apply coefs_le
      simp only [eval_add,eval_X,eval_one]
      exact (coefs_box ((bits_suffix hv).trans (Nat.le_add_right ..))).add
        (coefs_box ((bits_suffix (List.drop_suffix _ b)).trans (Nat.le_add_left ..)))
  apply hs.snd.congr
  rintro ⟨a,b⟩
  simp [addStep_eq a b a le_rfl]

theorem sub_fp : FP (fun t : Coefs × Coefs => sub t.1 t.2) :=
  add_fp.comp (FP.id.fst.pair (neg_fp.comp FP.id.snd))

theorem mul_fp : FP (fun t : Coefs × Coefs => mul t.1 t.2) := by
  let step := fun t : (Coefs × Coefs) × ℚ × Coefs =>
    add (scale t.2.1 t.1.2) (0::t.2.2)
  have he (t : Coefs × Coefs) (s : Coefs) : fold step t [] s = mul s t.2 := by
    induction s with
    | nil => rfl
    | cons x s ih => exact congrArg (fun l => add (scale x t.2) (0::l)) ih
  have hs : FP step := add_fp.comp ((scale_fp.comp (FP.id.snd.fst.pair FP.id.fst.snd)).pair
    ((FP.const 0).cons FP.id.snd.snd))
  apply (FP.reduce FP.id.fst (.const []) hs (coefsCost (growthPoly (X+1))) ?_).congr
    (fun t => he t _)
  rintro ⟨a,b⟩ s hv
  rw [he]
  apply coefs_le
  rw [eval_growthPoly,eval_add,eval_X,eval_one]
  exact (coefs_box ((bits_suffix hv).trans (Nat.le_add_right ..))).mul
    (coefs_box (Nat.le_add_left ..))

end PlanarHgas.BitModel
