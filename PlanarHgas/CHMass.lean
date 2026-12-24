import PlanarHgas.DCount
import PlanarHgas.CHPrimeGap
import PlanarHgas.CHProduct

/-! Counting depth of the aggregate weights in the primorial table.
The common scale N.size! is independent of both summation indices. -/

namespace PlanarHgas.CHR
open BitModel Finset

private abbrev Row := ℕ × ℕ × ℕ

private def test (t : (Row × ℕ) × ℕ) : ℤ :=
  let p := t.1.1.2.1
  let g := t.1.1.2.2
  let i := t.1.2
  let q := t.2
  if q ≠ p ∧ g ^ i % max p 1 = q % p then 1 else 0

private theorem test_fp : FP test := by
  have h := FP.id (A := (Row × ℕ) × ℕ)
  have p := h.fst.fst.snd.fst
  have r := powMod_fp.comp (h.fst.fst.snd.snd.pair (h.fst.snd.pair p))
  apply ((((h.snd.neq p).not.and (r.neq (h.snd.nmod p))).cond
    (.const 1) (.const 0))).congr
  simp [test,ne_eq]

theorem mass_gap :
    Gap (fun t : ℕ × ℕ × ℕ => (t.1.size.factorial:ℤ) * mass t.1 t.2.1 t.2.2) := by
  have h := FP.id (A := Row × ℕ)
  have hs := (prime_gap.comp (FP.id.snd.pair (h.fst.fst.comp FP.id.fst))).mulFP test_fp
  have ht := Gap.sum (h.fst.fst.nadd (.const 1)) hs
  apply (Gap.sum (FP.id.snd.fst.nsub (.const 1)) (h.snd.toInt.mulGap ht)).congr
  rintro ⟨N,p,g⟩
  simp only [mass,hits,Nat.cast_sum,Nat.cast_mul,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hp : 1 ≤ p := by have := mem_range.mp hi; omega
  apply sum_congr rfl
  intro q hq
  have hn : q ≤ N := Nat.le_of_lt_succ (mem_range.mp hq)
  simp only [test,hn,true_and,max_eq_left hp]
  by_cases h₁ : q.Prime <;> by_cases h₂ : q ≠ p ∧ g^i%p = q%p <;>
    simp [h₁,h₂,mul_comm]

theorem mass_one :
    DTime 1 (fun t : ℕ × ℕ × ℕ => mass t.1 t.2.1 t.2.2) := by
  have h := (FP.id (A := Row)).fst.size.factorial
  apply ((mass_gap.level_one.pair (.fp h)).map
    (FP.id.fst.toNat.ndiv FP.id.snd)).congr
  rintro ⟨N,p,g⟩
  simp [Int.toNat_mul,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

end PlanarHgas.CHR
