import PlanarHgas.CircuitCarry
import PlanarHgas.CircuitWeighted

/-! Test a signed sum of powers of two in constant depth. The block
radix exceeds four times the number of terms. The circuit reads every
adjacent pair of blocks in parallel, so it need not add the terms
sequentially or materialize their full binary sum. -/

namespace PlanarHgas.Circuits.Arithmetic
open BitWords

variable {n M d k P : ℕ}

noncomputable def total (xs : List (Atom n)) := weighted xs (fun a => 2^a.exponent)

private def high (k i : ℕ) (a : Atom n) :=
  if k*i ≤ a.exponent then 2^(a.exponent-k*i) else 0

private def block (k i : ℕ) (a : Atom n) :=
  if a.exponent < k*(i+1) then high k i a else 0

private theorem block_bound (k i : ℕ) (a : Atom n) : block k i a ≤ 2^k := by
  unfold block high
  rw [Nat.mul_succ]
  split_ifs
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  all_goals exact Nat.zero_le _

private theorem high_eq (k i : ℕ) (a : Atom n) :
    high k i a = block k i a + 2^k * high k (i+1) a := by
  by_cases h : a.exponent < k*(i+1)
  · simp [block,h,high,not_le.mpr h]
  have hl := Nat.le_of_not_gt h
  have hp : k*i ≤ a.exponent := by rw [Nat.mul_succ] at hl; omega
  simp only [block,high,if_neg h,if_pos hp,if_pos hl,zero_add,← pow_add]
  rw [Nat.mul_succ] at hl ⊢
  congr 1
  omega

private theorem weighted_high (xs : List (Atom n)) (k i : ℕ) (w : Word) :
    weighted xs (high k i) w = weighted xs (block k i) w +
      ((2^k : ℕ) : ℤ) * weighted xs (high k (i+1)) w := by
  induction xs with
  | nil => simp [weighted]
  | cons a xs ih =>
    have h (f : Atom n → ℕ) : weighted (a::xs) f w = a.sign w * f a + weighted xs f w := rfl
    rw [h,h,h,ih,high_eq k i a]
    push_cast
    ring

private theorem last_high {xs : List (Atom n)} (hp : ∀ a ∈ xs, a.exponent ≤ P)
    (hk : 0 < k) (w : Word) : weighted xs (high k (P+1)) w = 0 := by
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  have h : a.exponent < k*(P+1) := (hp _ ha).trans_lt
    ((Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ hk))
  simp [high,not_le.mpr h]

private theorem radix_size (P : ℕ) :
    4*P < 2^(P.log2+3) ∧ 2^(P.log2+3) ≤ 8*(P+1) := by
  have h : P < 2^(P.log2+1) := Nat.lt_log2_self
  by_cases hp : P = 0
  · subst P
    decide
  have he := Nat.log2_self_le hp
  rw [pow_succ] at h
  rw [pow_add]
  omega

private theorem local_test {L K : ℕ} {T B : ℤ} {u : ℕ → Word → ℤ}
    (hu : ∀ i, Small n M d K (u i)) (hl : L+1 ≤ M) (hm : 4*K+4 ≤ M) :
    Test n M (d+9) (fun w => ∃ i ≤ L, wins T i (localValue B T (u i w) (u (i+1) w)) ∧
      ∀ j ≤ L, i < j → |localValue B T (u j w) (u (j+1) w)| ≤ T) := by
  have hp : 2 ≤ M := by omega
  have hk : 2*K+1 ≤ M := by omega
  apply Test.ex hl
  intro i _
  apply Test.and _ _ hp
  · exact ((hu i).table (hu (i+1)) hp hk (fun x y => wins T i (localValue B T x y))).mono
      le_rfl (by omega)
  · apply Test.all hl
    intro j _
    exact (hu j).table (hu (j+1)) hp hk (fun x y => i < j → |localValue B T x y| ≤ T)

/-- A single polynomial controls fan-in given P as a common bound on
the number of atoms, their exponents, and their original gate fan-ins. -/
def signCost (P : ℕ) := P+1 + (4*(P*(8*(P+1)))+4)

theorem sign_test {xs : List (Atom n)} (hl : xs.length ≤ P)
    (hp : ∀ a ∈ xs, a.exponent ≤ P) (hc : ∀ a ∈ xs, Fits P d a.gate) :
    Test n (signCost P) (d+11) (fun w => 0 < total xs w) := by
  let k := P.log2+3
  let B := 2^k
  let T := 2*P
  let K := P*B
  let M := signCost P
  obtain ⟨hb,hu⟩ : 4*P < B ∧ B ≤ 8*(P+1) := radix_size P
  have hm : 4*K+4 ≤ M :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left P hu)) 4).trans
      (Nat.le_add_left _ _)
  have hm' : P+1 ≤ M := Nat.le_add_right _ _
  have hs (i : ℕ) : Small n M (d+2) K (weighted xs (block k i)) :=
    weighted_small _ (fun a ha => (hc a ha).mono (by omega) le_rfl)
      (fun a _ => block_bound k i a) (Nat.mul_le_mul_right B hl) hm
  apply (local_test (B := (B:ℤ)) (T := (T:ℤ)) hs hm' hm).congr
  intro w
  have hb' : 2 * (T : ℤ) < (B:ℤ) := by unfold T; omega
  have hd : 2 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ k by unfold k; omega)
  have hK : (K : ℤ) ≤ (T : ℤ) * ((B : ℤ)-1) := by
    have h : (B:ℤ) ≤ 2 * ((B:ℤ)-1) := by omega
    unfold K T
    push_cast
    linarith [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg P)]
  have h0 : total xs w = weighted xs (high k 0) w := by simp [total,weighted,high]
  rw [h0]
  exact (carry_test (by positivity) hb' (fun i => weighted xs (block k i) w)
    (fun i => weighted xs (high k i) w) (fun i => weighted_high xs k i w)
    (fun i => ((hs i).bound w).trans hK)
    (last_high hp (show 0 < k by unfold k; omega) w)).symm

end PlanarHgas.Circuits.Arithmetic
