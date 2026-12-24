import PlanarHgas.BitAlgSize
import PlanarHgas.AlgDiskHeight

/-!
# Coefficient heights from the binary ALGSUM decoder

All parsed coefficients, weights and endpoints fit in the original word
length. The bounds also cover unreduced rational inputs and signed zero.
-/

namespace PlanarHgas.BitWords

open DenseRat DenseRat.Height Subdivision Polynomial

/-- The numerical input budget for a single term. -/
structure SummandBound (k : ℕ) (t : Summand) : Prop where
  weight : Sized k t.1
  left : Sized k t.2.2.1
  right : Sized k t.2.2.2
  degree : (intPoly t.2.1).natDegree ≤ k
  coeffs : ∀ i, |(intPoly t.2.1).coeff i| ≤ (2 : ℤ)^k

variable {w : Word} {b : ℚ} {ts : List Summand} {L : ℕ}

theorem readRat_bound {u v : Word} (h : readRat u v = some b)
    (hu : u.length ≤ L) (hv : v.length ≤ L) : Sized L b := by
  obtain ⟨c, d, hc, hd, hn, rfl⟩ := readRat_spec.mp h
  have h1 := readInt_size hc
  have h2 := readInt_size hd
  exact Sized.of_frac hn (by omega) (by omega)

private theorem readInts_bound {xs : List Word} {a : List ℤ} (h : readInts xs = some a)
    (hl : (xs.map List.length).sum ≤ L) :
    ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^L := by
  unfold readInts at h
  induction xs generalizing a with
  | nil =>
    simp at h
    subst a
    intro i
    simp only [intPoly, coeff_zero, abs_zero]
    positivity
  | cons u ys ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨c,hc,z,hz,rfl⟩ := h
    rw [List.map_cons,List.sum_cons] at hl
    intro i
    cases i with
    | zero =>
      rw [coeff_intPoly, List.getElem?_cons_zero, Option.getD_some, ← Int.natCast_natAbs]
      have h' := readInt_size hc
      exact_mod_cast (Nat.size_le.mp (show c.natAbs.size ≤ L by omega)).le
    | succ i =>
      rw [coeff_intPoly, List.getElem?_cons_succ, ← coeff_intPoly]
      exact ih hz (by omega) i

theorem readSummand_bound {s : Summand} (h : readSummand w = some s)
    (hl : w.length ≤ L) : SummandBound L s := by
  have hdeg := readSummand_size h
  cases hu : unpack w with
  | none => simp [readSummand, hu] at h
  | some xs =>
    match xs with
    | cn :: cd :: ln :: ld :: rn :: rd :: ys =>
      simp [readSummand, hu, Option.bind_eq_some_iff] at h
      obtain ⟨c,hc,l,hleft,r,hright,a,ha,rfl⟩ := h
      rw [← pack_unpack hu, length_pack] at hl
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hl
      exact ⟨readRat_bound hc (by omega) (by omega), readRat_bound hleft (by omega) (by omega),
        readRat_bound hright (by omega) (by omega), (Nat.le_add_right _ 6).trans
          (hdeg.trans (by rw [← pack_unpack hu, length_pack]; exact hl)),
        readInts_bound ha (by omega)⟩
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] =>
      simp [readSummand, hu] at h

private theorem summands_bound {xs : List Word} (h : xs.mapM readSummand = some ts)
    (hl : (xs.map List.length).sum ≤ L) : ∀ t ∈ ts, SummandBound L t := by
  induction xs generalizing ts with
  | nil => simp at h; subst ts; simp
  | cons u ys ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨t, ht, us, hus, rfl⟩ := h
    rw [List.map_cons, List.sum_cons] at hl
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact readSummand_bound ht (by omega)
    · exact ih hus (by omega) s hs

theorem readAlg_bound (h : readAlg w = some (b,ts)) :
    Sized w.length b ∧ ts.length ≤ w.length ∧ ∀ t ∈ ts, SummandBound w.length t := by
  have hs := readAlg_size h
  have hl : ts.length ≤ w.length := (Nat.le_add_right _ _).trans hs
  cases hu : unpack w with
  | none => simp [readAlg, hu] at h
  | some xs =>
    match xs with
    | u :: v :: ys =>
      cases hb : readRat u v with
      | none => simp [readAlg, hu, hb] at h
      | some c =>
        cases ht : ys.mapM readSummand with
        | none => simp [readAlg, hu, hb, ht] at h
        | some us =>
          simp [readAlg, hu, hb, ht] at h
          obtain ⟨rfl,rfl⟩ := h
          have he := congrArg List.length (pack_unpack hu)
          rw [length_pack] at he
          simp only [List.map_cons, List.sum_cons, List.length_cons] at he
          exact ⟨readRat_bound hb (by omega) (by omega), hl, summands_bound ht (by omega)⟩
    | [] | [_] => simp [readAlg, hu] at h

end PlanarHgas.BitWords
