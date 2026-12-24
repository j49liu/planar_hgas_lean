import PlanarHgas.CHProduct
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! The cycle predicate in the residue table is an exact-order condition.
Möbius inversion expresses its indicator as a signed divisor sum. The
two-element field needs separate treatment because only exponent zero
is read by the predicate, even for the base zero. -/

namespace PlanarHgas.CHR
open Finset ArithmeticFunction
open scoped Classical

variable {p g : ℕ}

theorem cycle_two (g : ℕ) : cycle 2 g := by
  intro r hr hr'
  have hr1 : r = 1 := by omega
  subst r
  exact ⟨0,by decide,by simp,fun j hj _ => by omega⟩

private theorem unit_test {r : ℕ} (hr : r < p)
    (u v : (ZMod p)ˣ) (hu : (u:ZMod p) = g) (hv : (v:ZMod p) = r) (i : ℕ) :
    g^i % p = r ↔ u^i = v := by
  have h := ZMod.natCast_eq_natCast_iff (g^i) r p
  rw [Nat.cast_pow,Nat.ModEq,Nat.mod_eq_of_lt hr] at h
  rw [← h,← hu,← hv]
  exact ⟨fun he => Units.ext (by simpa using he),
    fun he => by simpa using congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) he⟩

private theorem cycle_unit (hp : p.Prime) (u : (ZMod p)ˣ) (hu : (u:ZMod p) = g) :
    cycle p g ↔ orderOf u = p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hc : Fintype.card (ZMod p)ˣ = p-1 := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
  constructor
  · intro h
    refine le_antisymm (orderOf_le_card_univ.trans_eq hc) (le_of_not_gt ?_)
    intro he
    obtain ⟨i,_,_,hi⟩ := h 1 hp.one_lt zero_lt_one
    have hi0 : 0 = i := hi 0 (by have := hp.one_lt; omega) (by
      rw [pow_zero,Nat.mod_eq_of_lt hp.one_lt])
    have hiu : orderOf u = i := hi _ he ((unit_test hp.one_lt u 1 hu
      (by simp) _).mpr (pow_orderOf_eq_one _))
    exact (orderOf_pos u).ne (hi0.trans hiu.symm)
  · intro ho r hr hr'
    have hcop : r.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr' hr)).symm
    let v := ZMod.unitOfCoprime r hcop
    let f := fun i : Fin (p-1) => u^i.val
    have hf : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card,hc,Fintype.card_fin]
      refine ⟨fun i j he => Fin.ext (pow_injOn_Iio_orderOf (x := u) ?_ ?_ he),rfl⟩
      · exact i.isLt.trans_eq ho.symm
      · exact j.isLt.trans_eq ho.symm
    have he := unit_test hr u v hu (ZMod.coe_unitOfCoprime r hcop)
    obtain ⟨i,hi⟩ := hf.surjective v
    refine ⟨i.val,i.isLt,(he _).mpr hi,fun j hj h => ?_⟩
    exact congrArg Fin.val (hf.injective (a₁ := ⟨j,hj⟩) (((he _).mp h).trans hi.symm))

def cycleBase (p g : ℕ) := if p = 2 then 1 else g

theorem cycle_order (hp : p.Prime) (hg : g < p) :
    cycle p g ↔ orderOf (cycleBase p g : ZMod p) = p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h₂ : p = 2
  · subst p
    simp [cycle_two,cycleBase]
  rw [cycleBase,if_neg h₂]
  by_cases hg0 : g = 0
  · subst g
    have hp' : 2 < p := by have := hp.two_le; omega
    apply iff_of_false
    · intro h
      obtain ⟨i,_,he,_⟩ := h 2 hp' zero_lt_two
      cases i with
      | zero => rw [pow_zero,Nat.mod_eq_of_lt hp.one_lt] at he; contradiction
      | succ i => simp at he
    · intro he
      have hu := pow_orderOf_eq_one ((0:ℕ) : ZMod p)
      rw [he,Nat.cast_zero,zero_pow (by omega : p-1 ≠ 0)] at hu
      exact zero_ne_one hu
  have hcop : g.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hg0) hg)).symm
  let u := ZMod.unitOfCoprime g hcop
  have hu : (u:ZMod p) = g := ZMod.coe_unitOfCoprime _ _
  rw [← hu,orderOf_units]
  exact cycle_unit hp u hu

private theorem exact_order_sum (m n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, moebius d * (if m ∣ n/d then 1 else 0) =
      if n = m then (1:ℤ) else 0 := by
  let f := fun i : ℕ => if i = m then (1:ℤ) else 0
  let g := fun i : ℕ => if m ∣ i then (1:ℤ) else 0
  have h (k : ℕ) (hk : 0 < k) : ∑ i ∈ k.divisors, f i = g k := by
    simp [f,g,Finset.sum_ite_eq',Nat.mem_divisors,hk.ne']
  have he := sum_eq_iff_sum_mul_moebius_eq.mp h n hn
  simp only [Int.cast_id] at he
  rw [Nat.sum_divisorsAntidiagonal (fun d i => moebius d * g i)] at he
  exact he

/-- The coefficient of μ(d) can be evaluated by a single modular power.
The upper bound p includes all divisors of p−1. -/
def cycleTest (p g d : ℕ) : ℤ :=
  if d ∣ p-1 ∧ cycleBase p g ^ ((p-1)/d) % max p 1 = 1 then 1 else 0

noncomputable def cycleCount (p g : ℕ) : ℤ :=
  ∑ d ∈ range p, moebius d * cycleTest p g d

theorem cycleCount_eq (hp : p.Prime) (hg : g < p) :
    cycleCount p g = if cycle p g then 1 else 0 := by
  let m := orderOf (cycleBase p g : ZMod p)
  have hn : 0 < p-1 := by have := hp.one_lt; omega
  have hm (i : ℕ) : m ∣ i ↔ cycleBase p g ^ i % p = 1 := by
    have he := ZMod.natCast_eq_natCast_iff (cycleBase p g ^ i) 1 p
    rw [Nat.cast_pow,Nat.cast_one,Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] at he
    exact orderOf_dvd_iff_pow_eq_one.trans he
  have hs : (p-1).divisors = (range p).filter (· ∣ p-1) := by
    ext d
    rw [Nat.mem_divisors,Finset.mem_filter,Finset.mem_range,and_iff_left hn.ne']
    exact ⟨fun h => ⟨Nat.lt_of_le_of_lt (Nat.le_of_dvd hn h) (by omega),h⟩,And.right⟩
  trans if p-1 = m then (1:ℤ) else 0
  · rw [← exact_order_sum m (p-1) hn,hs,Finset.sum_filter,cycleCount]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ∣ p-1
    · simp [cycleTest,hd,hm,max_eq_left hp.one_lt.le]
    · simp [cycleTest,hd]
  · exact if_congr (eq_comm.trans (cycle_order hp hg).symm) rfl rfl

end PlanarHgas.CHR
