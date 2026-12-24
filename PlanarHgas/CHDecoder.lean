import PlanarHgas.CHTable

/-! A decoder using only bounded sums, comparisons, index arithmetic
and bits of the succinct input. In particular the decoder never forms
the product of the primes or the integer output of the program. -/

namespace PlanarHgas.CHR

open BitWords FixedField Slp Finset
open scoped Classical

noncomputable section

def tableCycle (w : Word) (N p g : ℕ) : Prop :=
  ∀ r < p, 0 < r → ∃ i < p-1, lookup w N g (i+1) p = r ∧
    ∀ j < p-1, lookup w N g (j+1) p = r → j = i

def tableHits (w : Word) (N p g i : ℕ) :=
  ∑ q ∈ range (N+1),
    if q.Prime ∧ q ≠ p ∧ lookup w N g (i+1) p = q%p then 1 else (0 : ℕ)

def tableMass (w : Word) (N p g : ℕ) :=
  ∑ i ∈ range (p-1), i * tableHits w N p g i

def enabled (w : Word) (N j p z : ℕ) : Prop :=
  p.Prime ∧ ∃ g < p, tableCycle w N p g ∧ ∃ r < p,
    (lookup w N g (tableMass w N p g + 1) p * r)%p =
      (lookup w N 0 0 p * lookup w N 2 (j+1) p)%p ∧
    z < 32*N*r/p

def row (w : Word) (N j p : ℕ) :=
  ∑ z ∈ range (32*N), if enabled w N j p z then 1 else (0 : ℕ)

def value (w : Word) (N j : ℕ) :=
  (∑ p ∈ range (N+1), row w N j p) % (32*N)

def off (w : Word) (N j : ℕ) := 2*N ≤ value w N j ∧ value w N j ≤ 30*N

def decode (w : Word) (N : ℕ) : Prop :=
  ∃ j ≤ 2*N, off w N j ∧ value w N j < 16*N ∧ ∀ i < j, ¬ off w N i

def accepts (w : Word) : Prop :=
  ∃ N ≤ w.length, radix N ^ 4 = w.length ∧ decode w N

variable {n p g i j : ℕ} (P : Program n)

theorem lookup_power (ha : g < radix (cutoff n)) (he : i+1 < radix (cutoff n))
    (hp : p ∈ (cutoff n).primesLE) :
    lookup (table P) (cutoff n) g (i+1) p = g^i%p := by
  obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
  simpa only [Nat.add_sub_cancel,Nat.succ_ne_zero,if_false] using
    lookup_table P ha he hl hp.pos

theorem tableCycle_iff (hp : p ∈ (cutoff n).primesLE) (hg : g < p) :
    tableCycle (table P) (cutoff n) p g ↔ cycle p g := by
  have hl := Nat.le_of_mem_primesLE hp
  have hb := radix_large (cutoff n)
  have he (i) (hi : i < p-1) := lookup_power (g := g) (i := i) P (by omega) (by omega) hp
  unfold tableCycle cycle
  refine forall_congr' fun r => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun i => and_congr_right fun hi => ?_
  rw [he i hi]
  exact and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun hj => by rw [he j hj])

theorem tableMass_eq (hp : p ∈ (cutoff n).primesLE) (hg : g < p) :
    tableMass (table P) (cutoff n) p g = mass (cutoff n) p g := by
  have hl := Nat.le_of_mem_primesLE hp
  have hb := radix_large (cutoff n)
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [tableHits,hits,lookup_power P (by omega) (by omega) hp]

theorem cofactor (hp : p ∈ (cutoff n).primesLE) (hg : g < p) (hc : cycle p g) :
    lookup (table P) (cutoff n) g (tableMass (table P) (cutoff n) p g + 1) p =
      other (cutoff n) p % p := by
  have hl := Nat.le_of_mem_primesLE hp
  have hb := radix_large (cutoff n)
  have hm := (mass_le (cutoff n) p g).trans
    (Nat.mul_le_mul hl (Nat.mul_le_mul_right _ hl))
  rw [← Nat.mul_assoc] at hm
  rw [tableMass_eq P hp hg,lookup_power P (by omega) (by omega) hp]
  exact product_residue (Nat.prime_of_mem_primesLE hp) hc

private theorem residue_eq {N p : ℕ} (hp : p ∈ N.primesLE) (x : ℤ) (j r : ℕ) :
    (r < p ∧ (other N p % p * r)%p = ((x % (p:ℤ)).toNat * (2^j % p))%p) ↔
      r = weight N p (scaled x j) := by
  have ht := (Nat.prime_of_mem_primesLE hp).pos
  have h₁ : ((x % (p:ℤ)).toNat : ℤ) ≡ x [ZMOD p] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.mod_modEq _ _
  have h₂ : ((2^j % p : ℕ) : ℤ) ≡ (2:ℤ)^j [ZMOD p] := by
    rw [Int.natCast_emod,Nat.cast_pow,Nat.cast_ofNat]
    exact Int.mod_modEq _ _
  rw [weight_iff hp]
  apply and_congr Iff.rfl
  change (other N p % p * r) ≡ _ [MOD p] ↔ _
  rw [← Int.natCast_modEq_iff,Nat.cast_mul,Nat.cast_mul]
  exact ⟨fun h => h.trans (h₁.mul h₂),fun h => h.trans (h₁.mul h₂).symm⟩

theorem enabled_iff (hp : p ∈ (cutoff n).primesLE) (hj : j ≤ 2*cutoff n) (z : ℕ) :
    enabled (table P) (cutoff n) j p z ↔ z < portion (cutoff n) p (scaled P.output j) := by
  have hl := Nat.le_of_mem_primesLE hp
  have hprime := Nat.prime_of_mem_primesLE hp
  have hb := radix_large (cutoff n)
  have h₀ := lookup_table (a := 0) (e := 0) P (by omega) (by omega) hl hprime.pos
  rw [if_pos rfl] at h₀
  unfold enabled
  rw [h₀,lookup_power P (by omega) (by omega) hp]
  constructor
  · rintro ⟨_,g,hg,hc,r,hr,he,hz⟩
    rw [cofactor P hp hg ((tableCycle_iff P hp hg).mp hc)] at he
    have h := (residue_eq hp P.output j r).mp ⟨hr,he⟩
    rw [h] at hz
    exact hz
  · intro hz
    obtain ⟨g,hg,hc⟩ := cycle_exists hprime
    obtain ⟨hr,he⟩ := (residue_eq hp P.output j _).mpr rfl
    exact ⟨hprime,g,hg,(tableCycle_iff P hp hg).mpr hc,_,hr,
      by rw [cofactor P hp hg hc]; exact he,hz⟩

theorem value_eq (hj : j ≤ 2*cutoff n) :
    value (table P) (cutoff n) j = score (cutoff n) (scaled P.output j) := by
  rw [value,score,tally,Nat.primesLE_eq_filter_range,sum_filter]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [row,sum_boole,Nat.cast_id]
  split
  · rename_i h
    have ht := Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hp),h⟩
    have he : (range (32*cutoff n)).filter (enabled (table P) (cutoff n) j p) =
        range (portion (cutoff n) p (scaled P.output j)) := by
      ext z
      rw [mem_filter,mem_range,mem_range,enabled_iff P ht hj]
      exact and_iff_right_of_imp (fun hz => hz.trans (portion_bound ht _))
    rw [he,card_range]
  · rename_i h
    simp [enabled,h]

theorem accepts_table : accepts (table P) ↔ P.positive := by
  have ht : ∀ j ≤ 2*cutoff n, off (table P) (cutoff n) j ↔
      away (cutoff n) (scaled P.output j) := fun j hj => by rw [off,value_eq P hj,away]
  have hd : decode (table P) (cutoff n) ↔ firstTest (cutoff n) P.output := by
    unfold decode firstTest
    refine exists_congr fun j => and_congr_right fun hj => ?_
    rw [ht j hj,value_eq P hj]
    exact and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun i => forall_congr' fun hi => not_congr (ht i (by omega))))
  rw [← firstTest_program,← hd]
  unfold accepts
  rw [table_length]
  constructor
  · rintro ⟨N,_,he,h⟩
    have hh := Nat.pow_left_injective (by decide : 4 ≠ 0) he
    have := Nat.pow_left_injective (by decide : 4 ≠ 0) hh
    have hN : N = cutoff n := by omega
    rwa [hN] at h
  · intro h
    have := radix_large (cutoff n)
    exact ⟨_,(show cutoff n ≤ radix (cutoff n) by omega).trans
      (Nat.le_self_pow (by decide : 4 ≠ 0) _),rfl,h⟩

end
end PlanarHgas.CHR
