import PlanarHgas.ApproxSize
import PlanarHgas.BitAlgHeight
import PlanarHgas.RelationCandidateSize
import PlanarHgas.LatticeRunHeight

/-! The label budget L controls the operands of the bisection and
the scaled monomials. The bounds apply to labels produced internally
as well as to labels parsed from unreduced binary fractions. -/

namespace PlanarHgas.TraceTest

open BitWords DenseRat Lattice Subdivision

variable {s : Summand} {x : ℝ} {L d b : ℕ}

def weightCost (L d b : ℕ) := b + (L+1)*d + 1
def precisionCost (L d b : ℕ) := b + 1 + d + (L+1+1)*d
def bisectionSteps (L d b : ℕ) := L + 1 + precisionCost L d b
def endpointBits (L d b : ℕ) := approxBits L (precisionCost L d b)
def relationBits (L d b : ℕ) := 2 * weightCost L d b + 1

theorem weightBits_le (h : SummandBound L s) (d b : ℕ) :
    weightBits s d b ≤ weightCost L d b := by
  have hc := coarse_le (s := s) h.left h.right
  unfold weightBits weightCost
  gcongr

theorem weightPrecision_le (h : SummandBound L s) (d b : ℕ) :
    weightPrecision s d b ≤ precisionCost L d b := by
  have hc := coarse_le (s := s) h.left h.right
  unfold weightPrecision precisionCost
  gcongr

theorem weightSteps_le (h : SummandBound L s) (d b : ℕ) :
    coarse s + weightPrecision s d b ≤ bisectionSteps L d b :=
  Nat.add_le_add (coarse_le h.left h.right) (weightPrecision_le h d b)

/-- Both endpoints and the midpoint at any level of bisection. -/
theorem weight_bisect_size (h : SummandBound L s) {k : ℕ}
    (hk : k ≤ coarse s + weightPrecision s d b) :
    let p := bisectLabel s.2.1 s.2.2.1 s.2.2.2 k
    let E := endpointBits L d b
    Sized E p.1 ∧ Sized E p.2 ∧ Sized (E+E+1+2) ((p.1+p.2)/2) := by
  obtain ⟨hl,hr⟩ := bisect_size s.2.1 h.left h.right k
  have hn := hk.trans (weightSteps_le h d b)
  unfold bisectionSteps at hn
  have he : 2*(L+L+2*k)+1 ≤ endpointBits L d b := by
    unfold endpointBits approxBits
    gcongr
  exact ⟨hl.mono he,hr.mono he,((hl.mono he).add (hr.mono he)).div Sized.two⟩

theorem weight_approx_size (h : SummandBound L s) (d b : ℕ) :
    Sized (endpointBits L d b) (approx s (weightPrecision s d b)) :=
  (weight_bisect_size (d := d) (b := b) h le_rfl).1

/-- Every power up to d and its scaled value before rounding. -/
theorem weight_power_size (h : SummandBound L s) (d b : ℕ) (i : Fin (d+1)) :
    let t := approx s (weightPrecision s d b)
    let P := endpointBits L d b * d + 1
    Sized P (t^i.val) ∧ Sized (b+1+P) ((2:ℚ)^b * t^i.val) := by
  have hu := (weight_approx_size h d b).pow i.val
  have hk := hu.mono (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt)) 1)
  exact ⟨hk,(Sized.two_pow b).mul hk⟩

theorem weights_size (hx : (labelOf s).represents x) (h : SummandBound L s)
    (d b : ℕ) (i : Fin (d+1)) :
    (weights s d b i).natAbs.size ≤ weightCost L d b + 1 := by
  have hh := int_bits_of_abs (k := weightBits s d b) (z := weights s d b i)
    (by exact_mod_cast weights_bound hx d b i)
  exact hh.trans (Nat.succ_le_succ (weightBits_le h d b))

theorem weights_length (hx : (labelOf s).represents x) (h : SummandBound L s)
    (d b : ℕ) :
    (pack (intBlocks (List.ofFn (weights s d b)))).length ≤
      (d+1) * (2*(weightCost L d b + 1) + 5) :=
  vector_length _ (weights_size hx h d b)

theorem relationRows_bound (hx : (labelOf s).represents x) (h : SummandBound L s)
    (d b : ℕ) : ∀ v ∈ rows (weights s d b), sqLen v ≤ (2 : ℚ)^relationBits L d b := by
  intro v hv
  apply (rows_bound _ (weights_bound hx d b) v hv).trans
  exact pow_le_pow_right₀ (by decide)
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ (weightBits_le h d b)))

theorem relation_budget (h : SummandBound L s) (d b : ℕ) :
    budget (rows (weights s d b)).length (2 * weightBits s d b + 1) ≤
      budget (d+1) (relationBits L d b) := by
  rw [rows_length]
  have hw := weightBits_le h d b
  unfold budget relationBits
  gcongr

/-- This includes the initial matrix and every basis reached during
the invocation of short, up to and including the full exchange budget. -/
theorem relation_basis_size (hx : (labelOf s).represents x) (h : SummandBound L s)
    {k : ℕ} (hk : k ≤ budget (rows (weights s d b)).length (2 * weightBits s d b + 1)) :
    ∀ v ∈ run k (rows (weights s d b)), VecSized (loopBits (d+1) (relationBits L d b) + 2) v := by
  have hk' := hk.trans (relation_budget h d b)
  have hu := run_coordinates (rows_integral _) (relationRows_bound hx h d b)
    (k := k) (by rw [rows_length]; exact hk')
  rw [rows_length] at hu
  intro v hv i
  obtain ⟨z,hz,hh⟩ := hu v hv i
  rw [hz]
  exact int_cast_sized (int_bits_of_abs (by exact_mod_cast hh))

private theorem packed_rats {K : ℕ} (qs : List ℚ) (h : ∀ q ∈ qs, Sized K q) :
    (pack (ratBlocks qs)).length ≤ qs.length * (4*K + 10) := by
  induction qs with
  | nil => simp [pack,ratBlocks]
  | cons q qs ih =>
    obtain ⟨hn,hd⟩ := h q List.mem_cons_self
    specialize ih (fun t ht => h t (List.mem_cons_of_mem q ht))
    rw [ratBlocks,pack,pack,List.length_append,List.length_append,length_frame,length_frame,
      length_intWord,length_intWord,Int.natAbs_natCast,List.length_cons,Nat.succ_mul qs.length]
    omega

theorem basis_length {m K : ℕ} (vs : List (Vec m)) (h : ∀ v ∈ vs, VecSized K v) :
    (pack (vs.map (fun v => pack (ratBlocks (List.ofFn v))))).length ≤
      vs.length * (2*(m*(4*K + 10)) + 1) := by
  induction vs with
  | nil => simp [pack]
  | cons v vs ih =>
    have hv := h v List.mem_cons_self
    specialize ih (fun u hu => h u (List.mem_cons_of_mem v hu))
    have hs := packed_rats (K := K) (List.ofFn v) (by
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact hv i)
    rw [List.length_ofFn] at hs
    rw [List.map_cons,pack,List.length_append,length_frame,List.length_cons,Nat.succ_mul vs.length]
    omega

/-- Binary length with a separate frame for each rational row. -/
theorem relation_basis_length (hx : (labelOf s).represents x) (h : SummandBound L s)
    {k : ℕ} (hk : k ≤ budget (rows (weights s d b)).length (2 * weightBits s d b + 1)) :
    let K := loopBits (d+1) (relationBits L d b) + 2
    let vs := run k (rows (weights s d b))
    (pack (vs.map (fun v => pack (ratBlocks (List.ofFn v))))).length ≤
      (d+1) * (2*((d+2)*(4*K + 10)) + 1) := by
  simpa only [run_length,rows_length] using basis_length _ (relation_basis_size hx h hk)

/-- Intermediate sums in the last coordinate need not be as small as
the final sum, since cancellation may occur. -/
theorem candidate_partial_size (hx : (labelOf s).represents x) (h : SummandBound L s)
    (d b : ℕ) (t : Finset (Fin (d+1))) :
    (∑ i ∈ t, candidate s d b i * weights s d b i).natAbs.size ≤
      d + (candidateBits d b + weightCost L d b) + 1 := by
  have hc := (small_coeff (candidate_norm hx d b)).1
  have ht : t.card ≤ 2^d :=
    (Finset.card_le_univ t).trans (by rw [Fintype.card_fin]; exact Nat.lt_two_pow_self)
  have hs : |∑ i ∈ t, candidate s d b i * weights s d b i| ≤
      (2 : ℤ)^(d + (candidateBits d b + weightCost L d b)) := by
    rw [pow_add,pow_add]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ t, (2:ℤ)^candidateBits d b * 2^weightCost L d b := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hc i) ((weights_bound hx d b i).trans
          (pow_le_pow_right₀ (by decide) (weightBits_le h d b))) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  exact int_bits_of_abs (by exact_mod_cast hs)

/-- The input length in these bounds is the original summand block
length, allowing padded coefficients and unreduced rational endpoints. -/
theorem readSummand_relation_size {w : Word} (hw : readSummand w = some s)
    (hx : (labelOf s).represents x) (d b : ℕ) :
    let L := w.length
    weightBits s d b ≤ weightCost L d b ∧
    weightPrecision s d b ≤ precisionCost L d b ∧
    coarse s + weightPrecision s d b ≤ bisectionSteps L d b ∧
    (pack (intBlocks (List.ofFn (weights s d b)))).length ≤
      (d+1) * (2*(weightCost L d b + 1) + 5) ∧
    (pack (intBlocks (List.ofFn (candidate s d b)))).length ≤
      (d+1) * (2*(candidateBits d b + 1) + 5) := by
  have h := readSummand_bound hw le_rfl
  exact ⟨weightBits_le h d b,weightPrecision_le h d b,weightSteps_le h d b,
    weights_length hx h d b,candidate_length hx d b⟩

end PlanarHgas.TraceTest
