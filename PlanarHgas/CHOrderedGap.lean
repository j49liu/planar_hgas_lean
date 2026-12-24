import PlanarHgas.CHOrderedCount

/-! A single sum over binary indices counts ordered factorizations.
More than size(n) factors are impossible, so the verifier may cap k. -/
namespace PlanarHgas.BitModel
open CHR Finset

private theorem ordered_cap (n k : ℕ) : ordered n (min k n.size) = ordered n k := by
  rcases le_total k n.size with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,ordered_eq_zero (Nat.size_le.mp le_rfl),ordered_eq_zero (Nat.size_le.mp h)]

theorem ordered_gap : Gap (fun t : ℕ × ℕ => (ordered t.1 t.2 : ℤ)) := by
  have hn := (FP.id (A := ℕ × ℕ)).fst
  have hk := Small.cap FP.id.snd hn.size
  have hv := (hn.comp (FP.id (A := (ℕ × ℕ) × ℕ)).fst)
  have ht := (hv.digitProduct (hk.compFP FP.id.fst) FP.id.snd).neq hv
  refine ⟨_,_,(hn.nadd (.const 1)).npow hk,ht.cond (.const 1) (.const 0),?_⟩
  rintro ⟨n,k⟩
  dsimp only
  rw [← ordered_cap n k]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [ordered_eq_zero (by positivity)]
    simp [digitProduct]
  · rw [ordered_count hn le_rfl]
    simp

theorem minusOnePow_fp : FP (fun n : ℕ => (-1:ℤ)^n) := by
  apply (FP.id.odd.cond (.const (-1)) (.const 1)).congr
  intro n
  rcases Nat.even_or_odd n with h|h
  · simp [h,h.neg_one_pow]
  · simp [h,h.neg_one_pow]

theorem moebius_gap : Gap (fun n : ℕ => ArithmeticFunction.moebius n) := by
  have h := (minusOnePow_fp.comp (FP.id (A := ℕ × ℕ)).snd).mulGap ordered_gap
  exact (Gap.sum FP.id.size.fp h).congr (fun n => ordered_moebius le_rfl)

end PlanarHgas.BitModel
