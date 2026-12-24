import PlanarHgas.CHSign
import Mathlib.FieldTheory.Finite.Basic

/-! A counting identity for the cofactor modulo a prime. Aggregate the
multiplicities of the nonzero residue classes in a cyclic ordering.
All tests on the ordering are bounded by the prime. -/

namespace PlanarHgas.CHR

open Finset

variable {p g N : ℕ}

def cycle (p g : ℕ) : Prop :=
  ∀ r < p, 0 < r → ∃ i < p-1, g^i % p = r ∧
    ∀ j < p-1, g^j % p = r → j = i

theorem cycle_exists (hp : p.Prime) : ∃ g < p, cycle p g := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (ZMod p)ˣ)
  have hc : Fintype.card (ZMod p)ˣ = p-1 := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
  rw [Nat.card_eq_fintype_card,hc] at hu
  let f := fun i : Fin (p-1) => u ^ i.val
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card,hc,Fintype.card_fin]
    refine ⟨fun i j he => Fin.ext (pow_injOn_Iio_orderOf (x := u) ?_ ?_ he),rfl⟩
    · exact i.isLt.trans_eq hu.symm
    · exact j.isLt.trans_eq hu.symm
  refine ⟨(u : ZMod p).val,ZMod.val_lt _,?_⟩
  intro r hr hr'
  have hcop : r.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr' hr)).symm
  let v := ZMod.unitOfCoprime r hcop
  have he (i : Fin (p-1)) : (u : ZMod p).val ^ i.val % p = r ↔ f i = v := by
    have hh := ZMod.natCast_eq_natCast_iff ((u : ZMod p).val ^ i.val) r p
    rw [Nat.cast_pow,ZMod.natCast_zmod_val] at hh
    rw [Nat.ModEq,Nat.mod_eq_of_lt hr] at hh
    rw [← hh]
    exact ⟨fun h => Units.ext (by simpa [f,v] using h),
      fun h => by simpa [f,v] using congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) h⟩
  obtain ⟨i,hi⟩ := hf.surjective v
  exact ⟨i.val,i.isLt,(he i).mpr hi,fun j hj h =>
    congrArg Fin.val (hf.injective (((he ⟨j,hj⟩).mp h).trans hi.symm))⟩

def hits (N p g i : ℕ) : ℕ :=
  ∑ q ∈ range (N+1), if q.Prime ∧ q ≠ p ∧ g^i % p = q%p then 1 else 0

def mass (N p g : ℕ) := ∑ i ∈ range (p-1), i * hits N p g i

theorem hits_le (N p g i : ℕ) : hits N p g i ≤ N+1 := by
  unfold hits
  rw [sum_boole,Nat.cast_id]
  exact (card_filter_le _ _).trans_eq (card_range _)

theorem mass_le (N p g : ℕ) : mass N p g ≤ p * (p * (N+1)) := by
  have ht := sum_le_card_nsmul (range (p-1)) (fun i => i * hits N p g i) (p*(N+1))
    (fun i hi => Nat.mul_le_mul ((mem_range.mp hi).le.trans (Nat.sub_le _ _)) (hits_le _ _ _ _))
  rw [smul_eq_mul,card_range] at ht
  exact ht.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

theorem product_residue (hp : p.Prime) (hg : cycle p g) :
    g ^ mass N p g % p = other N p % p := by
  letI : Fact p.Prime := ⟨hp⟩
  change g ^ mass N p g ≡ other N p [MOD p]
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,other,Nat.cast_prod]
  let c (q i : ℕ) := if q.Prime ∧ q ≠ p ∧ g^i % p = q%p then i else 0
  have hm : mass N p g = ∑ q ∈ range (N+1), ∑ i ∈ range (p-1), c q i := by
    unfold mass hits c
    rw [sum_comm (s := range (N+1))]
    simp only [mul_sum,mul_ite,mul_one,mul_zero]
  have hs : N.primesLE.erase p = (range (N+1)).filter (fun q => q.Prime ∧ q ≠ p) := by
    ext i
    simp only [mem_erase,Nat.mem_primesLE,mem_filter,mem_range,Nat.lt_succ_iff]
    tauto
  rw [hm,← prod_pow_eq_pow_sum,hs,prod_filter]
  apply prod_congr rfl
  intro q _
  split
  · rename_i h
    have hn := hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp h.1).mpr h.2.symm)
    obtain ⟨i,hi,he,hu⟩ := hg (q%p) (Nat.mod_lt _ hp.pos) (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hn))
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp only [c,if_pos (show q.Prime ∧ q ≠ p ∧ g^i % p = q%p from ⟨h.1,h.2,he⟩)]
      rw [← Nat.cast_pow,ZMod.natCast_eq_natCast_iff]
      exact he
    · intro j hj hn
      exact if_neg (fun h' => hn (hu _ (mem_range.mp hj) h'.2.2))
  · rename_i h
    have hc : ∀ i, c q i = 0 := fun i =>
      if_neg (fun h' => h ⟨h'.1,h'.2.1⟩)
    simp [hc]

end PlanarHgas.CHR
