import PlanarHgas.BitSsr

/-!
# Linear output size for the binary reduction from SSR to ALGSUM

The estimate counts both levels of framing. It allows padded inputs,
signed zero, and decoding failures. The associated integral has denominator
degree at most eight times the number of square roots plus two.
-/

namespace PlanarHgas.BitWords

open DenseRat Polynomial

theorem length_pack_cons (u : Word) (xs : List Word) :
    (pack (u :: xs)).length = 2 * u.length + 1 + (pack xs).length := by
  rw [pack, List.length_append, length_frame]

private theorem readInt_min {u : Word} {c : ℤ} (h : readInt u = some c) : 2 ≤ u.length := by
  cases u with
  | nil => simp [readInt] at h
  | cons s u =>
    cases u with
    | nil => simp [readInt, readNat] at h
    | cons => simp

theorem length_algBits_integer (b : ℤ) (ts : List Summand) :
    (algBits b ts).length = 2 * b.natAbs.size + 12 + (pack (ts.map summandBits)).length := by
  rw [algBits, length_pack_cons, length_pack_cons, length_intWord, length_intWord,
    Rat.num_intCast, Rat.den_intCast]
  norm_num
  omega

theorem length_sqrtSummand (c a : ℤ) :
    (summandBits (sqrtSummand (c,a))).length =
      2 * (c.natAbs.size + (a+1).natAbs.size + a.natAbs.size) + 53 := by
  simp only [sqrtSummand, summandBits, ratBlocks, intBlocks, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, length_pack_cons, length_intWord, Rat.num_intCast,
    Rat.den_intCast, Int.natAbs_neg]
  norm_num [pack]
  omega

private theorem size_add_one (a : ℤ) : (a + 1).natAbs.size ≤ a.natAbs.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have h := Int.natAbs_add_le a 1
  have h' := Nat.lt_size_self a.natAbs
  omega

private theorem terms_size {xs : List Word} {ts : List SsrTerm}
    (h : readSsrTerms xs = some ts) :
    10 * ts.length ≤ (pack xs).length ∧
      (pack ((ts.map sqrtSummand).map summandBits)).length ≤ 13 * (pack xs).length := by
  induction xs using readSsrTerms.induct generalizing ts with
  | case1 => simp [readSsrTerms] at h; subst ts; simp [pack]
  | case2 => simp [readSsrTerms] at h
  | case3 u v ys ih =>
    cases hu : readInt u with
    | none => simp [readSsrTerms, hu] at h
    | some c =>
      cases hv : readInt v with
      | none => simp [readSsrTerms, hu, hv] at h
      | some a =>
        cases hy : readSsrTerms ys with
        | none => simp [readSsrTerms, hu, hv, hy] at h
        | some us =>
          simp [readSsrTerms, hu, hv, hy] at h
          subst ts
          obtain ⟨hcount, hsize⟩ := ih hy
          have hc := readInt_size hu
          have ha := readInt_size hv
          have hu' := readInt_min hu
          have hv' := readInt_min hv
          have hm := size_add_one a
          simp only [List.length_cons, List.map_cons, length_pack_cons, length_sqrtSummand]
          omega

/-- The bound holds for every successful parse, even before checking positivity. -/
theorem readSsr_size {w : Word} {b : ℤ} {ts : List SsrTerm} (h : readSsr w = some (b,ts)) :
    5 + 10 * ts.length ≤ w.length ∧
      (algBits b (ts.map sqrtSummand)).length ≤ 13 * w.length := by
  cases hw : unpack w with
  | none => simp [readSsr, hw] at h
  | some xs =>
    cases xs with
    | nil => simp [readSsr, hw] at h
    | cons u ys =>
      cases hu : readInt u with
      | none => simp [readSsr, hw, hu] at h
      | some c =>
        cases hy : readSsrTerms ys with
        | none => simp [readSsr, hw, hu, hy] at h
        | some us =>
          simp [readSsr, hw, hu, hy] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hcount, hsize⟩ := terms_size hy
          have hc := readInt_size hu
          have hu' := readInt_min hu
          rw [← pack_unpack hw, length_pack_cons, length_algBits_integer]
          omega

/-- The fixed no-instance has length twelve. All other outputs are at most
thirteen times as long as the original word. -/
theorem ssrToAlg_size (w : Word) : (ssrToAlg w).length ≤ max 12 (13 * w.length) := by
  have hz : (algBits 0 []).length = 12 := by decide
  cases h : readSsr w with
  | none => rw [ssrToAlg, h, hz]; exact le_max_left _ _
  | some p =>
    obtain ⟨b, ts⟩ := p
    simp only [ssrToAlg, h]
    split
    · exact (readSsr_size h).2.trans (le_max_right _ _)
    · rw [hz]
      exact le_max_left _ _

private theorem quadratic_degree (a : ℤ) : (intPoly [-a,0,1]).natDegree = 2 := by
  have he : intPoly [-a,0,1] = C (-a) + X ^ 2 := by simp [intPoly, sq]
  rw [he, natDegree_add_eq_right_of_natDegree_lt (by simp)]
  simp

theorem sqrt_degreeBound (b : ℤ) (ts : List SsrTerm) :
    (algInput b (ts.map sqrtSummand)).degreeBound = 2 + 8 * ts.length := by
  change 2 + (∑ i : Fin (ts.map sqrtSummand).length,
    (2 * (intPoly ((ts.map sqrtSummand).get i).2.1).natDegree + 4)) = _
  simp only [List.get_eq_getElem, List.getElem_map, sqrtSummand, quadratic_degree]
  simp
  omega

theorem ssrIntegral_degree (b : ℤ) (ts : List SsrTerm) :
    (pair (algIntegral selectDisk b (ts.map sqrtSummand))).D.natDegree ≤ 2 + 8 * ts.length := by
  rw [← sqrt_degreeBound b ts]
  exact (selectedIntegral_spec b (ts.map sqrtSummand)).2.2.2

end PlanarHgas.BitWords
