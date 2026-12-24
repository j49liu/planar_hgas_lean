import PlanarHgas.CHModuli

/-! Chinese remainder weights and a short approximation. The primorial
appears in the correctness proof. To specify a weight it suffices to
know two residues modulo one prime. -/

namespace PlanarHgas.CHR

open Finset

variable {N p : ℕ}

def other (N p : ℕ) := ∏ q ∈ N.primesLE.erase p, q

theorem other_mul (h : p ∈ N.primesLE) : other N p * p = primorial N :=
  (prod_erase_mul _ (fun q => q) h).trans (prod_primes N)

theorem other_coprime (h : p ∈ N.primesLE) : p.Coprime (other N p) := by
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hn,he⟩ := mem_erase.mp hq
  exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE h)
    (Nat.prime_of_mem_primesLE he)).mpr hn.symm

def weight (N p : ℕ) (x : ℤ) : ℕ := ((x * (other N p).gcdA p) % (p : ℤ)).toNat

theorem weight_lt (h : p ∈ N.primesLE) (x : ℤ) : weight N p x < p := by
  have hp := (Nat.prime_of_mem_primesLE h).pos
  unfold weight
  have := Int.emod_lt_of_pos (x * (other N p).gcdA p) (by omega : (0 : ℤ) < p)
  omega

theorem weight_spec (h : p ∈ N.primesLE) (x : ℤ) :
    (other N p : ℤ) * weight N p x ≡ x [ZMOD p] := by
  have hp := (Nat.prime_of_mem_primesLE h).pos
  have he : (weight N p x : ℤ) ≡ x*(other N p).gcdA p [ZMOD p] := by
    unfold weight
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.mod_modEq _ _
  apply (he.mul_left (other N p)).trans
  have hg := Nat.gcd_eq_gcd_ab (other N p) p
  rw [(other_coprime h).symm.gcd_eq_one,Nat.cast_one] at hg
  rw [Int.modEq_iff_dvd]
  refine ⟨x*(other N p).gcdB p,?_⟩
  linear_combination x * hg

theorem weight_iff (h : p ∈ N.primesLE) (x : ℤ) (r : ℕ) :
    r = weight N p x ↔ r < p ∧ (↑(other N p % p) : ℤ) * r ≡ x [ZMOD p] := by
  have hm : (↑(other N p % p) : ℤ) ≡ (other N p : ℤ) [ZMOD p] := by
    rw [Int.natCast_emod]
    exact Int.mod_modEq _ _
  constructor
  · rintro rfl
    exact ⟨weight_lt h x,(hm.mul_right _).trans (weight_spec h x)⟩
  · rintro ⟨hr,he⟩
    have ha := (hm.symm.mul_right _).trans (he.trans (weight_spec h x).symm)
    rw [Int.modEq_iff_dvd,← mul_sub] at ha
    have hh := (other_coprime h).isCoprime.dvd_of_dvd_mul_left ha
    have hk : r ≡ weight N p x [MOD p] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hh)
    exact hk.eq_of_lt_of_lt hr (weight_lt h x)

def reconstruction (N : ℕ) (x : ℤ) := ∑ p ∈ N.primesLE, other N p * weight N p x

theorem reconstruction_spec (N : ℕ) (x : ℤ) :
    x ≡ (reconstruction N x : ℤ) [ZMOD primorial N] := by
  rw [Int.modEq_iff_dvd,← prod_primes, Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hij
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primesLE hi)
      (Nat.prime_of_mem_primesLE hj)).mpr hij).isCoprime
  intro p hp
  rw [reconstruction,← sum_erase_add _ _ hp,Nat.cast_add,Nat.cast_mul,add_sub_assoc]
  apply dvd_add _ (Int.modEq_iff_dvd.mp (weight_spec hp x).symm)
  rw [Nat.cast_sum]
  apply Finset.dvd_sum
  intro q hq
  have hd : p ∣ other N q := dvd_prod_of_mem (fun t => t)
    (mem_erase.mpr ⟨(mem_erase.mp hq).1.symm,hp⟩)
  exact_mod_cast dvd_mul_of_dvd_left hd (weight N q x)

/-- Only five guard bits beyond the bit length of the prime cutoff
are needed in each summand. -/
def portion (N p : ℕ) (x : ℤ) := (32*N*weight N p x)/p

def tally (N : ℕ) (x : ℤ) := ∑ p ∈ N.primesLE, portion N p x

def score (N : ℕ) (x : ℤ) := tally N x % (32*N)

theorem portion_bound (h : p ∈ N.primesLE) (x : ℤ) : portion N p x < 32*N := by
  obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp h
  have := hp.pos
  exact (Nat.div_lt_iff_lt_mul this).mpr (Nat.mul_lt_mul_of_pos_left
    (weight_lt h x) (by omega))

theorem tally_bound (N : ℕ) (x : ℤ) : tally N x ≤ N*(32*N) := by
  have ht := sum_le_card_nsmul N.primesLE (fun p => portion N p x)
    (32*N) (fun p hp => (portion_bound hp x).le)
  rw [smul_eq_mul] at ht
  exact ht.trans (Nat.mul_le_mul_right _ (primes_count N))

private theorem rounding (N : ℕ) (x : ℤ) :
    let M := primorial N
    tally N x * M ≤ (32*N)*reconstruction N x ∧
      (32*N)*reconstruction N x ≤ tally N x * M + N*M := by
  intro M
  have ht (p : ℕ) (hp : p ∈ N.primesLE) :
      portion N p x * M ≤ 32*N*(other N p*weight N p x) ∧
      32*N*(other N p*weight N p x) ≤ portion N p x * M + M := by
    have hl := Nat.div_mul_le_self (32*N*weight N p x) p
    have hh := (Nat.div_lt_iff_lt_mul (Nat.prime_of_mem_primesLE hp).pos).mp
      (Nat.lt_succ_self ((32*N*weight N p x)/p))
    have he : M = other N p * p := (other_mul hp).symm
    rw [he,portion]
    constructor
    · convert Nat.mul_le_mul_left (other N p) hl using 1 <;> ring
    · rw [Nat.succ_eq_add_one] at hh
      convert Nat.mul_le_mul_left (other N p) hh.le using 1 <;> ring
  rw [tally,reconstruction,sum_mul,mul_sum]
  refine ⟨sum_le_sum fun p hp => (ht p hp).1,?_⟩
  apply (sum_le_sum (s := N.primesLE) (fun p hp => (ht p hp).2)).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (primes_count N)) _

theorem score_spec (N : ℕ) (x : ℤ) :
    let M : ℤ := primorial N
    let U : ℤ := (N : ℤ)*M
    let T : ℤ := (score N x : ℤ)*M
    ∃ k : ℤ, T ≤ 32*N*x + k*(32*U) ∧ 32*N*x + k*(32*U) ≤ T+U := by
  intro M U T
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (reconstruction_spec N x)
  have he : (tally N x : ℤ) = score N x + (32:ℤ)*N*((tally N x / (32*N) : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div (tally N x) (32*N)).symm
  have hh : (tally N x : ℤ)*M ≤ 32*N*(reconstruction N x : ℤ) ∧
      (32:ℤ)*N*(reconstruction N x : ℤ) ≤ tally N x*M + N*M := by
    unfold M
    exact_mod_cast rounding N x
  refine ⟨k - ((tally N x / (32*N) : ℕ) : ℤ),?_⟩
  unfold T U M
  unfold M at hh
  constructor
  · linear_combination hh.1 + 32 * (N : ℤ) * hk - (primorial N : ℤ) * he
  · linear_combination hh.2 - 32 * (N : ℤ) * hk + (primorial N : ℤ) * he

end PlanarHgas.CHR
