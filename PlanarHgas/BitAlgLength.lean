import PlanarHgas.BitAlgHeight
import PlanarHgas.BitSsrSize
import PlanarHgas.IntegralFieldSize
import PlanarHgas.IntegralProgramSize

/-!
# Polynomial output length for ALGSUM to INTSIGN

The common denominator bounds accumulated during the construction also
bound the least common multiple actually used by the integer encoder.
Consequently the clearance cost is quadratic in the final height budget.
All input words are covered, including parsing and label failures.
-/

namespace PlanarHgas.BitWords

open DenseRat DenseRat.Height Subdivision Polynomial

variable {k d : ℕ} {p : Fraction} {b : ℚ} {ts : List Summand}

private theorem sum_bound (hb : Sized k b) (ht : ∀ t ∈ ts, SummandBound k t)
    (hc : checks ts = true) :
    PairBound (k + 3 + (termCost k + 1) * ts.length) (sumFraction selectDisk b ts) := by
  induction ts with
  | nil =>
    rw [sumFraction, List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact offset_bound (Small.of_sized hb)
  | cons t ts ih =>
    obtain ⟨c,a,l,r⟩ := t
    rw [checks, Bool.and_eq_true, validLabel_spec] at hc
    obtain ⟨⟨x, hx⟩, hrest⟩ := hc
    have ha : intPoly a ≠ 0 := by
      intro he
      apply hx.2.1
      change ((intPoly a).map (algebraMap ℤ ℝ)).eval (l : ℝ) = 0
      rw [he, Polynomial.map_zero, eval_zero]
    have h := ht _ List.mem_cons_self
    have hterm := term_bound ha h.degree h.coeffs h.left h.right h.weight
    have htail := ih (fun s hs => ht _ (List.mem_cons_of_mem _ hs)) hrest
    change PairBound (termCost k) (weighted c (rootFraction a (selectDisk a l r).1
      (selectDisk a l r).2)) at hterm
    rw [sumFraction, List.length_cons, Nat.mul_succ]
    generalize selectDisk a l r = uv at hterm ⊢
    obtain ⟨u,v⟩ := uv
    exact (hterm.combine htail).mono (by omega)

private theorem lcm_dvd {xs : List ℚ} (h : Clears d xs) : commonLcm xs ∣ d := by
  induction xs with
  | nil => exact one_dvd _
  | cons x xs ih =>
    rw [commonLcm]
    exact Nat.lcm_dvd (h x List.mem_cons_self) (ih h.tail)

private theorem cleared_size {xs : List ℚ} (hc : commonLcm xs ≤ 2^k)
    (h : ∀ q ∈ xs, |q| ≤ (2 : ℚ)^k) {z : ℤ} (hz : z ∈ clear (commonLcm xs) xs) :
    z.natAbs.size ≤ k + k + 1 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  have hval := clear_coeff q _ (dvd_commonLcm hq)
  have he : |((q.num * ((commonLcm xs / q.den : ℕ) : ℤ) : ℤ) : ℝ)| ≤ (2 : ℝ)^(k+k) := by
    rw [hval, abs_mul, Nat.abs_cast, pow_add]
    exact mul_le_mul (by exact_mod_cast hc) (by exact_mod_cast h q hq)
      (abs_nonneg _) (by positivity)
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at he
  refine Nat.size_le.mpr (lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide)
    (Nat.lt_succ_self (k+k)) : 2^(k+k) < 2^(k+k+1)))
  exact_mod_cast he

private theorem packed_ints (zs : List ℤ) (h : ∀ z ∈ zs, z.natAbs.size ≤ k) :
    (pack (intBlocks zs)).length ≤ zs.length * (2*(k+2)+1) := by
  induction zs with
  | nil => simp [pack, intBlocks]
  | cons z zs ih =>
    have hz := h z List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change (pack (intWord z :: intBlocks zs)).length ≤ _
    rw [pack, List.length_append, length_frame, length_intWord, List.length_cons,
      Nat.succ_mul zs.length]
    omega

/-- Header and two coefficient lists, each of length at most k and with
integer magnitudes at most 2^(2k) after clearing. -/
def algPairCost (k : ℕ) := 2*(k+1)+1 + (k+k)*(2*(k+k+1+2)+1)

theorem integerPair_size (hp : PairBound k p) :
    (pairBits (integerPair p)).length ≤ algPairCost k := by
  obtain ⟨d, hd, hd', ha, hb⟩ := hp
  have hcl : Clears d (p.1 ++ p.2) := by
    intro x hx
    exact (List.mem_append.mp hx).elim (ha.den x) (hb.den x)
  have hc := (Nat.le_of_dvd hd (lcm_dvd hcl)).trans hd'
  have hm : ∀ q ∈ p.1 ++ p.2, |q| ≤ (2 : ℚ)^k := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact (le_mass hq).trans ha.norm
    · exact (le_mass hq).trans hb.norm
  let c := commonLcm (p.1 ++ p.2)
  have hsz : (pack (intBlocks (clear c (p.1 ++ p.2)))).length ≤
      (k+k)*(2*(k+k+1+2)+1) := by
    apply (packed_ints _ (fun _ h => cleared_size hc hm h)).trans
    rw [clear, List.length_map, List.length_append]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add ha.len hb.len)
  have hn : (clear c p.1).length.size ≤ k := by
    rw [clear, List.length_map]
    exact Nat.size_le.mpr (ha.len.trans_lt Nat.lt_two_pow_self)
  change (pack (natWord (clear c p.1).length :: intBlocks (clear c p.1 ++ clear c p.2))).length ≤ _
  rw [show clear c p.1 ++ clear c p.2 = clear c (p.1 ++ p.2) by simp [clear],
    pack, List.length_append, length_frame, length_natWord]
  exact Nat.add_le_add (by omega : 2*((clear c p.1).length.size+1)+1 ≤ 2*(k+1)+1) hsz

/-- One constant offset and at most `L` additions of weighted root integrals. -/
def algBudget (L : ℕ) := L + 3 + (termCost L + 1) * L

/-- A polynomial in the input length, including space for the fixed rejection word. -/
def algIntegralCost (L : ℕ) := algPairCost (algBudget L) + 22

private theorem decoded_bound (hb : Sized k b) (hl : ts.length ≤ k)
    (ht : ∀ t ∈ ts, SummandBound k t) :
    (pairBits (algIntegral selectDisk b ts)).length ≤ algPairCost (algBudget k) := by
  rw [algIntegral]
  split
  · rename_i hc
    have hm : Small 0 (-1) := ⟨by norm_num, by norm_num⟩
    have h := (sum_bound hb ht hc).weighted hm
    rw [Nat.zero_add] at h
    exact integerPair_size (h.mono (by unfold algBudget; gcongr))
  · have h0 : Small 0 0 := ⟨by norm_num, by norm_num⟩
    exact integerPair_size ((offset_bound h0).mono (by unfold algBudget; omega))

theorem algToIntegral_length (w : Word) : (algToIntegral w).length ≤ algIntegralCost w.length := by
  cases h : readAlg w with
  | none =>
    simp only [algToIntegral,h]
    have hlen : (pairBits (GasInput.fixedPair false)).length ≤ 22 := by decide
    exact hlen.trans (Nat.le_add_left _ _)
  | some s =>
    obtain ⟨b,ts⟩ := s
    obtain ⟨hb,hl,ht⟩ := readAlg_bound h
    simp only [algToIntegral,h]
    exact (decoded_bound hb hl ht).trans (Nat.le_add_right _ _)

theorem algIntegralCost_mono {m n : ℕ} (h : m ≤ n) : algIntegralCost m ≤ algIntegralCost n := by
  have hs := simpleBits_mono h h
  have he : endpointCost m ≤ endpointCost n := by unfold endpointCost; gcongr
  have ht : termCost m ≤ termCost n := by
    unfold termCost
    exact Nat.add_le_add h (rootCost_mono h (by gcongr))
  have hb : algBudget m ≤ algBudget n := by unfold algBudget; gcongr
  unfold algIntegralCost algPairCost
  gcongr

open IntegralField Slp.Emit

theorem algToGas_length (w : Word) :
    (algToGas w).length ≤ fieldCost (algIntegralCost w.length) := by
  apply (integralToGas_length (algToIntegral w)).trans
  have h := algToIntegral_length w
  unfold fieldCost
  gcongr

theorem algToProgram_length (w : Word) :
    (algToProgram w).length ≤ hermiteWordBound (algIntegralCost w.length) :=
  (integralToProgram_length _).trans (hermiteWordBound_mono (algToIntegral_length w))

theorem ssrToIntegral_length (w : Word) :
    (ssrToIntegral w).length ≤ algIntegralCost (12 + 13 * w.length) :=
  (algToIntegral_length _).trans (algIntegralCost_mono
    ((ssrToAlg_size w).trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))))

theorem ssrToGas_length (w : Word) :
    (ssrToGas w).length ≤ fieldCost (algIntegralCost (12 + 13 * w.length)) := by
  apply (integralToGas_length (ssrToIntegral w)).trans
  have h := ssrToIntegral_length w
  unfold fieldCost
  gcongr

theorem ssrToProgram_length (w : Word) :
    (ssrToProgram w).length ≤ hermiteWordBound (algIntegralCost (12 + 13 * w.length)) :=
  (integralToProgram_length _).trans (hermiteWordBound_mono (ssrToIntegral_length w))

end PlanarHgas.BitWords
