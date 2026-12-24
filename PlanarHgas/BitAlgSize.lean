import PlanarHgas.BitAlgSum

/-!
# Binary input length and the denominator degree in the ALGSUM reduction

The inner frames account for all coefficient positions, including high
zeros. The outer framing more than covers the factor of two introduced
when a complex denominator is multiplied by its conjugate.
-/

namespace PlanarHgas.BitWords

open DenseRat Polynomial

private theorem degree_slots (a : List ℤ) : (intPoly a).natDegree ≤ a.length := by
  apply natDegree_le_of_degree_le
  apply le_of_lt
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_intPoly, List.getElem?_eq_none hi]
  rfl

private theorem readInts_slots {xs : List Word} {a : List ℤ} (h : readInts xs = some a) :
    a.length = xs.length := by
  unfold readInts at h
  induction xs generalizing a with
  | nil => simp at h; subst a; rfl
  | cons u xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨c, _, b, hb, rfl⟩ := h
    exact congrArg Nat.succ (ih hb)

theorem readSummand_size {w : Word} {s : Summand} (h : readSummand w = some s) :
    (intPoly s.2.1).natDegree + 6 ≤ w.length := by
  cases hu : unpack w with
  | none => simp [readSummand, hu] at h
  | some xs =>
    match xs with
    | cn :: cd :: ln :: ld :: rn :: rd :: ys =>
      simp [readSummand, hu, Option.bind_eq_some_iff] at h
      obtain ⟨c, _, l, _, r, _, a, ha, rfl⟩ := h
      rw [← pack_unpack hu, length_pack]
      simp only [List.length_cons]
      have hs := readInts_slots ha
      have hd := degree_slots a
      omega
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] =>
      simp [readSummand, hu] at h

private theorem summands_size {xs : List Word} {ts : List Summand} (b : ℚ)
    (h : xs.mapM readSummand = some ts) :
    ts.length + (algInput b ts).degreeBound ≤ (pack xs).length + 2 := by
  induction xs generalizing ts with
  | nil => simp at h; subst ts; simp [algInput, AlgSum.degreeBound, pack]
  | cons u xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨t, ht, ys, hy, rfl⟩ := h
    have hs := readSummand_size ht
    have htail := ih hy
    have hb : (algInput b (t :: ys)).degreeBound =
        2 * (intPoly t.2.1).natDegree + 4 + (algInput b ys).degreeBound := by
      change 2 + (∑ i : Fin (ys.length + 1),
        (2 * (intPoly ((t :: ys).get i).2.1).natDegree + 4)) = _
      rw [Fin.sum_univ_succ, add_left_comm]
      rfl
    rw [hb, List.length_cons, pack, List.length_append, length_frame]
    omega

/-- A successful parse bounds both the number of terms and the degree
budget for the rational integral, regardless of label validity. -/
theorem readAlg_size {w : Word} {b : ℚ} {ts : List Summand} (h : readAlg w = some (b,ts)) :
    ts.length + (algInput b ts).degreeBound ≤ w.length := by
  cases hu : unpack w with
  | none => simp [readAlg, hu] at h
  | some xs =>
    match xs with
    | u :: v :: ys =>
      have hy : ys.mapM readSummand = some ts := by
        cases hb : readRat u v with
        | none => simp [readAlg, hu, hb] at h
        | some c =>
          cases ht : ys.mapM readSummand with
          | none => simp [readAlg, hu, hb, ht] at h
          | some us =>
            simp [readAlg, hu, hb, ht] at h
            rw [h.2]
      rw [← pack_unpack hu, pack, pack, List.length_append, List.length_append,
        length_frame, length_frame]
      have hs := summands_size b hy
      omega
    | [] | [_] => simp [readAlg, hu] at h

/-- On all binary words the denominator degree is at most the input
length, except for the fixed degree-two output on short malformed words. -/
theorem algToIntegral_degree (w : Word) :
    ∃ p, readPair (algToIntegral w) = some p ∧ (pair p).valid ∧
      (pair p).D.natDegree ≤ max 2 w.length := by
  cases h : readAlg w with
  | none =>
    rw [algToIntegral, h]
    refine ⟨_, readPair_pairBits _, (GasInput.fixed_spec false).1, ?_⟩
    change (intPoly (GasInput.fixedPair false).2).natDegree ≤ _
    rw [show (GasInput.fixedPair false).2 = [1,0,1] by decide,
      show intPoly [1,0,1] = 1 + X ^ 2 by simp [intPoly, sq],
      natDegree_add_eq_right_of_natDegree_lt (by simp), natDegree_X_pow]
    exact le_max_left _ _
  | some p =>
    obtain ⟨b, ts⟩ := p
    rw [algToIntegral, h]
    obtain ⟨hv, _, _, hd⟩ := selectedIntegral_spec b ts
    refine ⟨_, readPair_pairBits _, hv, hd.trans ?_⟩
    have hs := readAlg_size h
    omega

end PlanarHgas.BitWords
