import PlanarHgas.EmitBits
import Mathlib.NumberTheory.Chebyshev

/-! A concrete system of moduli for the integer straight-line program.
We use all primes up to an explicit exponential bound. The elementary
lcm estimate suffices for the primorial lower bound. -/

namespace PlanarHgas.CHR

open Slp Finset

def span (n : ℕ) := 2^(n+5)
def cutoff (n : ℕ) := span n * span n + span n * span n

theorem cutoff_eq (n : ℕ) : cutoff n = 2^(2*n+11) := by
  rw [cutoff,← Nat.mul_two,span,← pow_add,← pow_succ]
  congr 1
  omega

theorem cutoff_pos (n : ℕ) : 0 < cutoff n := by rw [cutoff_eq]; positivity

theorem primes_count (N : ℕ) : N.primesLE.card ≤ N := by
  rw [Nat.primesLE_eq_filter_Icc_one]
  apply (card_filter_le _ _).trans
  simp

theorem prod_primes (N : ℕ) : ∏ p ∈ N.primesLE, p = primorial N := by
  rw [Nat.primesLE_eq_filter_range,primorial]

theorem modulus_bits (N : ℕ) : primorial N ≤ 2^(2*N) := by
  rw [pow_mul]
  exact primorial_le_four_pow N

private theorem lower_lcm {k : ℕ} (hk : 4 ≤ k) : 2^k ≤ Nat.lcmUpto (k+k) := by
  have he : k+k+1 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have ht := Chebyshev.two_pow_le_mul_lcmUpto (k+k)
  rw [pow_add] at ht
  exact le_of_mul_le_mul_left (ht.trans (Nat.mul_le_mul_right _ he))
    (show 0 < 2^k by positivity)

private theorem span_large (n : ℕ) : cutoff n < 2^span n := by
  rw [cutoff_eq,span]
  apply Nat.pow_lt_pow_right (by decide)
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+5 = n+5+1 by omega,pow_succ]
    omega

theorem modulus_lower (n : ℕ) : 2^span n ≤ primorial (cutoff n) := by
  have hs : 32 ≤ span n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ n+5 by omega)
  have hl : 2^(span n * span n) ≤ Nat.lcmUpto (cutoff n) :=
    lower_lcm (by nlinarith)
  have hu : Nat.lcmUpto (cutoff n) ≤ (primorial (cutoff n)) ^ span n := by
    rw [Nat.lcmUpto_eq_prod_pow_log,← prod_primes,← prod_pow]
    apply prod_le_prod'
    intro p hp
    have h := (Nat.prime_of_mem_primesLE hp).two_le
    exact Nat.pow_le_pow_right (by omega)
      (Nat.log_lt_of_lt_pow (cutoff_pos n).ne'
        ((span_large n).trans_le (Nat.pow_le_pow_left h _))).le
  rw [pow_mul] at hl
  exact le_of_not_gt (fun h => (Nat.pow_lt_pow_left h (by omega : span n ≠ 0)).not_ge (hl.trans hu))

theorem register_bound {n : ℕ} (p : Program n) (i : Fin (n+1)) :
    (p.val i).natAbs ≤ 2^(2^n) := by
  induction p with
  | one =>
    have h : i = 0 := by omega
    subst i
    decide
  | @step n p op j k ih =>
    let B := 2^(2^n)
    have h : 2 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ 2^n by exact Nat.one_le_pow _ _ (by decide))
    have hs : 2^(2^(n+1)) = B * B := by
      rw [pow_succ 2 n,Nat.mul_two,pow_add]
    rw [hs]
    have ht := Nat.mul_le_mul_left B h
    rw [Nat.mul_two] at ht
    induction i using Fin.lastCases with
    | cast i =>
      rw [Program.val_old]
      exact (ih i).trans ((Nat.le_add_right _ _).trans ht)
    | last =>
      rw [Program.val_new]
      cases op with
      | add => exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (ih j) (ih k)).trans ht)
      | sub => exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (ih j) (ih k)).trans ht)
      | mul =>
        rw [Op.apply,Int.natAbs_mul]
        exact Nat.mul_le_mul (ih j) (ih k)

theorem output_bound {n : ℕ} (p : Program n) :
    8*p.output.natAbs ≤ primorial (cutoff n) := by
  apply le_trans _ (modulus_lower n)
  apply le_trans (Nat.mul_le_mul_left 8 (register_bound p (Fin.last n)))
  change 2^3 * 2^(2^n) ≤ _
  rw [← pow_add,span,pow_add 2 n]
  apply Nat.pow_le_pow_right (by decide)
  have : 0 < 2^n := by positivity
  omega

/-- Compute the residue of every register in one forward pass. -/
def residues (m : ℕ) : {n : ℕ} → Program n → Vector ℤ (n+1)
  | _, .one => Vector.singleton (1 % (m : ℤ))
  | _, .step p op i j =>
    let v := residues m p
    v.push (op.apply v[i.val] v[j.val] % (m : ℤ))

theorem residues_spec (m : ℕ) {n : ℕ} (p : Program n) (i : Fin (n+1)) :
    (residues m p)[i.val] = p.val i % (m : ℤ) := by
  induction p with
  | one =>
    have h : i = 0 := by omega
    subst i
    rfl
  | @step n p op j k ih =>
    induction i using Fin.lastCases with
    | cast i =>
      simp only [residues,Fin.val_castSucc,Vector.getElem_push_lt i.isLt,
        ih,Program.val_old]
    | last =>
      simp only [residues,Fin.val_last,Vector.getElem_push_eq,ih,Program.val_new]
      cases op with
      | add => exact (Int.add_emod _ _ _).symm
      | sub => exact (Int.sub_emod _ _ _).symm
      | mul => exact (Int.mul_emod _ _ _).symm

def residue (m : ℕ) {n : ℕ} (p : Program n) := (residues m p)[n]

theorem residue_spec (m : ℕ) {n : ℕ} (p : Program n) : residue m p = p.output % (m : ℤ) :=
  residues_spec m p (Fin.last _)

theorem residues_bound {m : ℕ} (hm : 0 < m) {n : ℕ} (p : Program n) (i : Fin (n+1)) :
    0 ≤ (residues m p)[i.val] ∧ (residues m p)[i.val] < (m : ℤ) := by
  rw [residues_spec]
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

end PlanarHgas.CHR
