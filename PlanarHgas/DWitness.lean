import PlanarHgas.DClassification
import PlanarHgas.Oracle

/-! Every NP verifier can be tested by one threshold at level one.
The most significant one bit of a positive index marks the end of the
witness. Both zero and one decode to the empty witness. -/

namespace PlanarHgas.BitModel
open BitWords

private def witness (i : ℕ) : Word := (natWord i).take (i.size - 1)

private theorem witness_fp : FP witness :=
  FP.natWord.take (FP.id.size.fp.nsub (.const 1))

private theorem witness_length {i k : ℕ} (hi : i < 2^(k+1)) : (witness i).length ≤ k := by
  have := Nat.size_le.mpr hi
  rw [witness,List.length_take]
  omega

private theorem marked_bits (w : Word) : (magnitude (w ++ [true])).bits = w ++ [true] := by
  induction w with
  | nil => exact Nat.one_bits
  | cons b w ih =>
    have h : magnitude (w ++ [true]) ≠ 0 := by
      intro e
      simp [e] at ih
    change (Nat.bit b (magnitude (w ++ [true]))).bits = b :: (w ++ [true])
    rw [Nat.bits_append_bit _ _ (fun e => (h e).elim),ih]

private theorem witness_marked (w : Word) : witness (magnitude (w ++ [true])) = w := by
  rw [witness,natWord,← Nat.size_eq_bits_len,marked_bits]
  simp [List.append_assoc]

private theorem positive (n : ℕ) (p : ℕ → Prop) :
    0 < votes n p ↔ ∃ i < n, p i := by
  classical
  rw [votes,Finset.sum_boole,Nat.cast_id,Finset.card_pos]
  simp [Finset.Nonempty]

theorem InNP.timeAt_one {P : Language} (h : InNP P) : TimeAt 1 P := by
  obtain ⟨k,v,hk,hv,he⟩ := h
  have hf : FP (fun t : Word × ℕ => v (t.1,witness t.2)) :=
    hv.comp (FP.id.fst.pair (witness_fp.comp FP.id.snd))
  have hl := DTime.threshold ((hk.add (.const 1)).powTwo) (.const 0) (DTime.fp (d := 0) hf)
  refine ⟨_,hl.oracle,fun x => ?_⟩
  rw [he,decide_eq_true_eq,positive]
  constructor
  · rintro ⟨i,hi,ha⟩
    exact ⟨witness i,witness_length hi,ha⟩
  · rintro ⟨w,hw,ha⟩
    refine ⟨magnitude (w ++ [true]),?_,?_⟩
    · apply (magnitude_bound _).trans_le
      exact Nat.pow_le_pow_right (by decide) (by simpa using hw)
    · rwa [witness_marked]

end PlanarHgas.BitModel
