import PlanarHgas.RelationCandidate
import PlanarHgas.BitNumbers
import PlanarHgas.LatticeHeight

/-! The constant monomial gives a comparison vector for the lattice
algorithm at every trial degree. This bounds the size of the returned
candidate even when the trial will reject it. -/

namespace PlanarHgas.TraceTest

open BitWords DenseRat Lattice

variable {s : Summand} {x : ℝ}

theorem weights_zero (s : Summand) (d b : ℕ) : weights s d b 0 = (2 : ℤ)^b := by
  simp only [weights, Fin.val_zero, pow_zero, mul_one]
  rw [← round_intCast (α := ℚ) ((2 : ℤ)^b)]
  push_cast
  rfl

def candidateBits (d b : ℕ) := d+1 + (2*b+1)

theorem candidate_norm (hx : (labelOf s).represents x) (d b : ℕ) :
    sqLen (code (weights s d b) (candidate s d b)) ≤ (2 : ℚ)^candidateBits d b := by
  let w := weights s d b
  have hrow : row w 0 ∈ rows w := List.mem_ofFn.mpr ⟨0,rfl⟩
  obtain ⟨c,he⟩ := (mem_lattice_iff w _).mp (lattice_mem hrow)
  have hc : c ≠ 0 := by
    intro hz
    have h := congrFun he (Fin.castSucc 0)
    rw [row_first,code_first,hz,Pi.zero_apply] at h
    norm_num at h
  have h := (candidate_spec hx d b).2 c hc
  change sqLen (code w _) ≤ (2 : ℚ)^(d+1) * sqLen (code w c) at h
  rw [← he,sqLen_row] at h
  rw [candidateBits,pow_add]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show w 0 = (2 : ℤ)^b from weights_zero s d b, pow_succ (2:ℚ) (2*b), Nat.mul_comm 2 b,
    pow_mul]
  push_cast
  linarith [one_le_pow₀ (one_le_pow₀ (show (1:ℚ) ≤ 2 by decide) (n := b)) (n := 2)]

theorem candidate_size (hx : (labelOf s).represents x) (d b : ℕ) :
    (∀ i, (candidate s d b i).natAbs.size ≤ candidateBits d b + 1) ∧
      (∑ i, candidate s d b i * weights s d b i).natAbs.size ≤ candidateBits d b + 1 := by
  obtain ⟨hc,hw⟩ := small_coeff (candidate_norm hx d b)
  exact ⟨fun i => int_bits_of_abs (by exact_mod_cast hc i), int_bits_of_abs (by exact_mod_cast hw)⟩

/-- Account for the sign, the high zero and the binary framing of each integer. -/
theorem intBlocks_length {k : ℕ} (a : List ℤ) (ha : ∀ z ∈ a, z.natAbs.size ≤ k) :
    (pack (intBlocks a)).length ≤ a.length * (2*k + 5) := by
  induction a with
  | nil => simp [pack,intBlocks]
  | cons z a ih =>
    have hz := ha z List.mem_cons_self
    specialize ih (fun u hu => ha u (List.mem_cons_of_mem z hu))
    change (pack (intWord z :: intBlocks a)).length ≤ _
    rw [pack,List.length_append,length_frame,length_intWord,List.length_cons,Nat.succ_mul a.length]
    omega

theorem vector_length {n k : ℕ} (f : Fin n → ℤ) (hf : ∀ i, (f i).natAbs.size ≤ k) :
    (pack (intBlocks (List.ofFn f))).length ≤ n * (2*k + 5) := by
  have h : ∀ z ∈ List.ofFn f, z.natAbs.size ≤ k := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact hf i
  simpa only [List.length_ofFn] using intBlocks_length _ h

theorem candidate_length (hx : (labelOf s).represents x) (d b : ℕ) :
    (pack (intBlocks (List.ofFn (candidate s d b)))).length ≤
      (d+1) * (2*(candidateBits d b + 1) + 5) :=
  vector_length _ (candidate_size hx d b).1

end PlanarHgas.TraceTest
