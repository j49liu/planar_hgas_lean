import PlanarHgas.FPGenQuery

/-!
# Using the least coefficient exponents of Section 2

The standard emitter counts magnitude bits, which may exceed the least
admissible exponent by one. This version also realizes Section 6 with
the exact exponents, including exponent zero for the zero polynomial.
-/

namespace PlanarHgas.BitModel
open Polynomial DenseRat Slp BitWords

def coefficientBits : List ℤ → ℕ
  | [] => 0
  | z :: xs => max (Nat.clog 2 z.natAbs) (coefficientBits xs)

theorem coefficientBits_le (xs : List ℤ) (b : ℕ) :
    coefficientBits xs ≤ b ↔ ∀ i, |(intPoly xs).coeff i| ≤ (2 : ℤ)^b := by
  simp only [coeff_intPoly]
  induction xs with
  | nil => simp [coefficientBits]
  | cons z xs ih =>
    have h : Nat.clog 2 z.natAbs ≤ b ↔ |z| ≤ (2 : ℤ)^b := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), ← Int.natCast_natAbs]
      norm_cast
    rw [coefficientBits, max_le_iff, h, ih]
    constructor
    · rintro ⟨h₀,hs⟩ (_|i)
      · exact h₀
      · exact hs i
    · exact fun h => ⟨h 0,fun i => h (i+1)⟩

theorem coefficientBits_zero {xs : List ℤ} (h : intPoly xs = 0) :
    coefficientBits xs = 0 :=
  Nat.eq_zero_of_le_zero ((coefficientBits_le xs 0).mpr (by simp [h]))

theorem emitter_overhead (xs : List ℤ) :
    coefficientBits xs ≤ Emit.bits xs ∧ Emit.bits xs ≤ coefficientBits xs + 1 := by
  refine ⟨(coefficientBits_le xs _).mpr (Emit.bits_bound xs),?_⟩
  induction xs with
  | nil => simp [Emit.bits, coefficientBits]
  | cons z xs ih =>
    have h : z.natAbs.size ≤ Nat.clog 2 z.natAbs + 1 := by
      apply Nat.size_le.mpr
      rw [pow_succ]
      have hl := Nat.le_pow_clog (by decide : 1 < 2) z.natAbs
      have hp : 0 < (2 : ℕ)^Nat.clog 2 z.natAbs := by positivity
      omega
    rw [coefficientBits,Emit.bits,log2_succ]
    omega

theorem coefficientBits_small : Small coefficientBits := by
  have hb (xs : List ℤ) : coefficientBits xs ≤ bits xs :=
    (emitter_overhead xs).1.trans (emitBits_bound xs)
  refine ⟨?_, X, fun xs => by rw [eval_X]; exact hb xs⟩
  let step := fun (x : ℤ) (k : ℕ) => max (Nat.clog 2 x.natAbs) k
  have he (xs : List ℤ) : xs.foldr step 0 = coefficientBits xs := by
    induction xs with
    | nil => rfl
    | cons z xs ih => rw [List.foldr_cons, ih, coefficientBits]
  apply (FP.foldr (z := 0) (f := step)
    (FP.id.fst.natAbs.clog.fp.nmax FP.id.snd) (X+1) ?_).congr he
  intro xs
  rw [he,bits_nat,eval_add,eval_X,eval_one]
  exact Nat.add_le_add_right ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (hb xs)) _

namespace Builder

/-- The parameters n, τ, τ₁, k, q as unary iteration counts. -/
def preciseNumbers (t : Lists) :=
  let n := Emit.degree t.1
  let b := coefficientBits t.1
  let c := coefficientBits t.2
  (List.replicate n (), List.replicate b (), List.replicate c (),
    List.replicate (Newton.steps n b c) (), List.replicate (Newton.separationBits n b c) ())

theorem preciseNumbers_fp : FP preciseNumbers := by
  have hn : Small (fun t : Lists => Emit.degree t.1) := by
    refine ⟨deg_fp.comp (asRat_fp.comp FP.id.fst),X,fun t => ?_⟩
    rw [eval_X]
    exact (Emit.degree_le_length _).trans ((length_le _).trans (Nat.le_add_right ..))
  have hb : Small (fun t : Lists => coefficientBits t.1) :=
    ⟨coefficientBits_small.fp.comp FP.id.fst,X,fun t => by
      rw [eval_X]; exact (emitter_overhead _).1.trans
        ((emitBits_bound _).trans (Nat.le_add_right ..))⟩
  have hc : Small (fun t : Lists => coefficientBits t.2) :=
    ⟨coefficientBits_small.fp.comp FP.id.snd,X,fun t => by
      rw [eval_X]; exact (emitter_overhead _).1.trans
        ((emitBits_bound _).trans (Nat.le_add_left ..))⟩
  exact hn.unary.pair (hb.unary.pair (hc.unary.pair
    ((hn.steps hb hc).unary.pair (hn.separation hb hc).unary)))

/-- Generate the sign query with the least τ and τ₁. As for denseQuery,
the first list represents the denominator. -/
def preciseWord (t : Lists × ℤ) : Word :=
  let n := Emit.degree t.1.1
  if 2 ≤ n then
    Emit.programBits (Emit.query n (coefficientBits t.1.1) (coefficientBits t.1.2)
      (read t.1.1) (read t.1.2) t.2).2
  else zeroProgram

private theorem preciseWord_replicate {n : ℕ} (hn : 0 < n) (b c : ℕ) (d a : List ℤ) (σ : ℤ) :
    compileWords (completed (request (List.replicate n ()) (List.replicate b ())
      (List.replicate c ()) (List.replicate (Newton.steps n b c) ()) d a),
      List.replicate (Newton.separationBits n b c) (),-σ) =
      Emit.programBits (Emit.query n b c (read d) (read a) σ).2 := by
  have h := completed_eq (List.replicate n ()) (List.replicate b ()) (List.replicate c ())
    (List.replicate (Newton.steps n b c) ()) d a (by simpa using hn)
  simp only [List.length_replicate] at h
  rw [h,tape,compileWords_spec]
  rfl

theorem preciseWord_fp : FP preciseWord := by
  let req := fun x : Lists =>
    let t := preciseNumbers x
    request t.1 t.2.1 t.2.2.1 t.2.2.2.1 x.1 x.2
  have hr : FP req := by
    have h := preciseNumbers_fp
    have hn := h.fst.length
    have hs := shape_fp.comp h.fst
    have hd := hn.pair (h.snd.fst.pair FP.id.fst)
    have ha := (indices_fp.comp h.fst).pair (h.fst.pair (h.snd.snd.fst.pair FP.id.snd))
    have hv := ((FP.const 1).pair (hn.nsub (.const 1))).pair (FP.const ((0,0) : Key))
    exact hs.pair (hd.pair (ha.pair (h.snd.snd.snd.fst.pair hv)))
  have h := preciseNumbers_fp.comp (A := Lists × ℤ) FP.id.fst
  have hl := completed_fp.comp (hr.comp (A := Lists × ℤ) FP.id.fst)
  have hc := compileWords_fp.comp (hl.pair (h.snd.snd.snd.snd.pair FP.id.snd.ineg))
  apply (((FP.const 2).nle h.fst.length).cond hc (.const zeroProgram)).congr
  rintro ⟨⟨d,a⟩,σ⟩
  simp only [preciseWord,req,preciseNumbers,List.length_replicate,decide_eq_true_eq]
  split
  · rename_i hn
    exact preciseWord_replicate (by omega : 0 < Emit.degree d) _ _ _ _ _
  · rfl

theorem preciseWord_spec {d a : List ℤ} {σ : ℤ} (hv : (Emit.input d a).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable) (hσ : σ = 1 ∨ σ = -1) :
    (0 < (σ : ℝ) * (Emit.input d a).value ↔ Emit.posSLP (preciseWord ((d,a),σ))) := by
  simp only [preciseWord]
  split
  · rename_i hn
    rw [Emit.posSLP_programBits]
    rw [Emit.degree_eq] at hn ⊢
    have h := Emit.query_spec (a := Emit.input d a) hv hn hs
      ((coefficientBits_le d _).mp le_rfl) ((coefficientBits_le a _).mp le_rfl) hσ
    have he (xs : List ℤ) : read xs = (intPoly xs).coeff := funext fun i => (coeff_intPoly xs i).symm
    rw [he,he]
    exact h.2
  · rename_i hn
    have h := (Emit.denseQuery_spec hv hs hσ).2
    rw [Emit.denseQuery, if_neg hn] at h
    rw [show zeroProgram = Emit.programBits (Program.one.step .sub 0 0) from rfl,
      Emit.posSLP_programBits]
    exact h

end Builder
end PlanarHgas.BitModel
