import PlanarHgas.BitReductions

/-! A quadratic output length bound for the binary inverse chart. -/

namespace PlanarHgas.IntegralField
open BitWords

private theorem ints_size {xs : List Word} {zs : List ℤ} (h : readInts xs = some zs) :
    zs.length = xs.length ∧ ∀ z ∈ zs, z.natAbs.size ≤ (xs.map List.length).sum := by
  unfold readInts at h
  induction xs generalizing zs with
  | nil => simp at h; subst zs; simp
  | cons u xs ih =>
    cases hu : readInt u with
    | none => simp [hu] at h
    | some z =>
      cases he : xs.mapM readInt with
      | none => simp [hu,he] at h
      | some ys =>
        simp [hu,he] at h
        subst zs
        obtain ⟨hl, hz⟩ := ih he
        simp only [List.length_cons, hl, List.map_cons, List.sum_cons]
        refine ⟨trivial, ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · have := readInt_size hu
          omega
        · exact (hz t ht).trans (Nat.le_add_left _ _)

/-- Every decoded coefficient fits in the input bit budget, including
when magnitude words carry leading zeros. -/
theorem readPair_bounds {w : Word} {a d : List ℤ} (h : readPair w = some (a,d)) :
    a.length + d.length ≤ w.length ∧ ∀ z ∈ a ++ d, |z| ≤ (2:ℤ)^w.length := by
  cases hu : unpack w with
  | none => simp [readPair, hu] at h
  | some xs =>
    cases xs with
    | nil => simp [readPair, hu] at h
    | cons k ys =>
      cases hn : readNat k with
      | none => simp [readPair, hu, hn] at h
      | some n =>
        cases he : readInts ys with
        | none => simp [readPair, hu, hn, he] at h
        | some zs =>
          by_cases hle : n ≤ zs.length
          · simp [readPair, hu, hn, he, hle] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hl, hz⟩ := ints_size he
            rw [← pack_unpack hu, length_pack, ← List.length_append, List.take_append_drop]
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            refine ⟨by omega, ?_⟩
            intro z hmem
            have ht := hz z hmem
            rw [← Int.natCast_natAbs]
            exact_mod_cast (Nat.size_le.mp (show z.natAbs.size ≤
              2 * (k.length + (ys.map List.length).sum) + (ys.length+1) by omega)).le
          · simp [readPair, hu, hn, he, hle] at h

private theorem pack_cons_length (x : Word) (xs : List Word) :
    (pack (x::xs)).length = 2*x.length + 1 + (pack xs).length := by
  rw [pack, List.length_append, length_frame]

private theorem rat_size {B : ℕ} (xs : List ℚ)
    (h : ∀ q ∈ xs, ∃ z : ℤ, q = (z:ℚ) ∧ |z| ≤ (2:ℤ)^B) :
    (pack (ratBlocks xs)).length ≤ xs.length * (2*B+14) := by
  induction xs with
  | nil => simp [ratBlocks, pack]
  | cons q xs ih =>
    have ht := ih (fun t hm => h t (List.mem_cons_of_mem _ hm))
    obtain ⟨z, rfl, hz⟩ := h _ List.mem_cons_self
    have hu : z.natAbs.size ≤ B + 1 := by
      apply Nat.size_le.mpr
      rw [← Int.natCast_natAbs] at hz
      exact (show z.natAbs ≤ 2^B by exact_mod_cast hz).trans_lt
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    rw [ratBlocks, pack_cons_length, pack_cons_length, Rat.num_intCast, Rat.den_intCast,
      length_intWord, length_intWord, List.length_cons, Nat.succ_mul xs.length (2*B+14)]
    have h₁ : ((↑(1:ℕ) : ℤ).natAbs).size = 1 := by decide
    rw [h₁]
    omega

/-- The field contains a degree header and two integer-valued coefficient
arrays. Both arrays use the rational encoding with denominator one. -/
def fieldCost (L : ℕ) := 2*(L+3)+1 + 2*(L+2)*(2*(L+2)+14)

theorem reduce_size (a d : List ℤ) {L : ℕ} (hl : d.length ≤ L)
    (h : ∀ z ∈ a ++ d, |z| ≤ (2 : ℤ)^L) :
    (fieldBits (reduce a d)).length ≤ fieldCost L := by
  let r := reduce a d
  have hd : r.1 ≤ L+1 := (reduce_degree a d).trans (Nat.add_le_add_right hl 1)
  have hn : r.1.size ≤ L+2 := Nat.size_le.mpr
    ((Nat.lt_succ_of_le hd).trans (Nat.lt_two_pow_self (n := L+2)))
  have he := reduce_bits a d (fun z hz => h z (List.mem_append_left _ hz))
    (fun z hz => h z (List.mem_append_right _ hz))
  rw [max_self] at he
  let xs := List.ofFn r.2.1 ++ List.ofFn r.2.2
  have hx : xs.length ≤ 2*(L+2) := by
    unfold xs
    rw [List.length_append, List.length_ofFn, List.length_ofFn]
    omega
  have hb : (pack (ratBlocks xs)).length ≤ xs.length * (2*(L+2)+14) := by
    apply rat_size
    intro q hq
    rcases List.mem_append.mp hq with ha | hd
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨x, _, h₁, _, h₂, _⟩ := he i
      exact ⟨x, h₁, h₂⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      obtain ⟨_, y, _, h₁, _, h₂⟩ := he i
      exact ⟨y, h₁, h₂⟩
  change (fieldBits r).length ≤ _
  rw [fieldBits, pack_cons_length, length_natWord]
  exact Nat.add_le_add (by omega : 2*(r.1.size + 1) + 1 ≤ 2*(L+3)+1)
    (hb.trans (Nat.mul_le_mul_right _ hx))

theorem readPair_reduce_size {w : Word} {a d : List ℤ} (h : readPair w = some (a,d)) :
    (fieldBits (reduce a d)).length ≤ fieldCost w.length := by
  obtain ⟨hl, hc⟩ := readPair_bounds h
  exact reduce_size a d (by omega) hc

end PlanarHgas.IntegralField

namespace PlanarHgas.BitWords

/-- The total transformation has quadratic output length, including
inputs whose binary framing cannot be decoded. -/
theorem integralToGas_length (w : Word) :
    (integralToGas w).length ≤ IntegralField.fieldCost w.length := by
  cases he : readPair w with
  | none =>
    rw [integralToGas, he]
    exact IntegralField.reduce_size [] [] (Nat.zero_le _) (by simp)
  | some p =>
    obtain ⟨a,d⟩ := p
    rw [integralToGas, he]
    exact IntegralField.readPair_reduce_size he

end PlanarHgas.BitWords
