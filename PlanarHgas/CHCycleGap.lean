import PlanarHgas.CHCycleCount
import PlanarHgas.DArithmetic
import PlanarHgas.Gap
import PlanarHgas.CHPrimeGap

/-! A signed-counting implementation of the cycle test. Multiplying by the
scaled prime indicator suppresses composite table moduli. -/

namespace PlanarHgas.CHR
open BitModel ArithmeticFunction
open scoped Classical

theorem cycleTest_fp : FP (fun t : (ℕ × ℕ) × ℕ => cycleTest t.1.1 t.1.2 t.2) := by
  have hp := (FP.id (A := (ℕ × ℕ) × ℕ)).fst.fst
  have hn := hp.nsub (.const 1)
  have hg := (hp.neq (.const 2)).cond (.const 1) FP.id.fst.snd
  have hmod := powMod_fp.comp (hg.pair ((hn.ndiv FP.id.snd).pair hp))
  have hd := (hn.nmod FP.id.snd).neq (.const 0)
  apply ((hd.and (hmod.neq (.const 1))).cond (.const 1) (.const 0)).congr
  simp [cycleTest,cycleBase,Nat.dvd_iff_mod_eq_zero]

theorem cycleCount_gap :
    Gap (fun t : ℕ × ℕ => cycleCount t.1 t.2) :=
  Gap.sum FP.id.fst ((moebius_gap.comp FP.id.snd).mulFP cycleTest_fp)

theorem cycle_gap_of_prime_gap
    (hp : Gap (fun n : ℕ => if n.Prime then (n.size.factorial:ℤ) else 0)) :
    Gap (fun t : ℕ × ℕ =>
      if t.1.Prime ∧ t.2 < t.1 ∧ cycle t.1 t.2 then (t.1.size.factorial:ℤ) else 0) := by
  have hlt : FP (fun t : ℕ × ℕ => if t.2 < t.1 then (1:ℤ) else 0) :=
    ((FP.id.snd.nlt FP.id.fst).cond (.const 1) (.const 0)).congr (by simp)
  apply ((hp.comp FP.id.fst).mul (cycleCount_gap.mulFP hlt)).congr
  rintro ⟨p,g⟩
  by_cases h : p.Prime
  · by_cases hg : g < p
    · simp [h,hg,cycleCount_eq h hg]
    · simp [h,hg]
  · simp [h]

theorem cycle_gap :
    Gap (fun t : ℕ × ℕ =>
      if t.1.Prime ∧ t.2 < t.1 ∧ cycle t.1 t.2 then (t.1.size.factorial:ℤ) else 0) :=
  cycle_gap_of_prime_gap ((prime_gap.comp (FP.id.pair FP.id)).congr (by simp))

end PlanarHgas.CHR
