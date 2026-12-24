import PlanarHgas.CHOrderedGap
import PlanarHgas.CHPerfectPower

/-! One signed count for the prime indicator, scaled by the factorial
of the common bit bound. The scale is independent of the candidate. -/
namespace PlanarHgas.BitModel
open CHR Finset

private theorem prime_not_power {n : ℕ} (hp : n.Prime) :
    ¬ ∃ a k : ℕ, 2 ≤ k ∧ a^k = n := by
  rintro ⟨a,k,hk,he⟩
  have h : a ∣ n := he ▸ dvd_pow_self a (by omega : k ≠ 0)
  rcases hp.eq_one_or_self_of_dvd a h with rfl|rfl
  · rw [one_pow] at he
    exact hp.ne_one he.symm
  · have hlt := Nat.pow_lt_pow_right hp.one_lt (show 1 < k by omega)
    rw [pow_one,he] at hlt
    exact lt_irrefl _ hlt

private theorem prime_sum_gap :
    Gap (fun t : ℕ × ℕ => ∑ i ∈ range t.2.size,
      (-1:ℤ)^i * (↑(t.2.size.factorial/(i+1)) : ℤ) * ordered t.1 (i+1)) := by
  have h := FP.id (A := (ℕ × ℕ) × ℕ)
  have hi := h.snd.nadd (.const 1)
  have hw := (minusOnePow_fp.comp h.snd).imul (h.fst.snd.size.factorial.ndiv hi).toInt
  exact Gap.sum FP.id.snd.size.fp (hw.mulGap (ordered_gap.comp (h.fst.fst.pair hi)))

theorem prime_gap :
    Gap (fun t : ℕ × ℕ =>
      if t.1 ≤ t.2 ∧ t.1.Prime then (t.2.size.factorial : ℤ) else 0) := by
  have h := FP.id (A := ℕ × ℕ)
  have hvalid := ((h.fst.nle h.snd).and ((FP.const 2).nle h.fst)).and
    (Powers.test_fp.comp h.fst).not
  apply ((hvalid.cond (.const 1) (.const 0)).mulGap prime_sum_gap).congr
  rintro ⟨n,N⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  by_cases hN : n ≤ N
  · by_cases hn : 2 ≤ n
    · by_cases ht : Powers.test n = true
      · have hp : ¬ n.Prime := fun hp => prime_not_power hp ((Powers.test_spec hn).mp ht)
        simp [ht,hp]
      · have hpow := mt (Powers.test_spec hn).mpr ht
        rw [ordered_prime hn (Nat.size_le_size hN) hpow]
        simp [hN,hn,Bool.eq_false_iff.mpr ht]
    · have hp : ¬ n.Prime := fun hp => hn hp.two_le
      simp [hn,hp]
  · simp [hN]

end PlanarHgas.BitModel
