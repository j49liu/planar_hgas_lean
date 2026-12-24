import PlanarHgas.DTime

/-! Deterministic binary search with a relativized comparison test.
The endpoints are inclusive, so a search of width zero is immediate. -/

namespace PlanarHgas.BitModel.DTime
open Polynomial

private def midpoint (s : ℕ × ℕ) := (s.1+s.2)/2

private def shrink (b : Bool) (s : ℕ × ℕ) :=
  if b then (midpoint s + 1,s.2) else (s.1,midpoint s)

private def descend (t : ℕ) (s : ℕ × ℕ) :=
  shrink (decide (midpoint s < t)) s

private theorem interval {t n : ℕ} (ht : t ≤ n) (i : ℕ) :
    let s := (descend t)^[i] (0,n)
    s.1 ≤ t ∧ t ≤ s.2 ∧ s.2 ≤ n ∧ ∀ j, n < 2^(i+j) → s.2-s.1 < 2^j := by
  induction i with
  | zero => simp [ht]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize (descend t)^[i] (0,n) = s at ih ⊢
    obtain ⟨hl,hu,hb,hd⟩ := ih
    have hh (j : ℕ) (h : n < 2^(i+1+j)) : s.2-s.1 < 2^j*2 := by
      rw [show i+1+j = i+(j+1) by omega] at h
      simpa [pow_succ] using hd (j+1) h
    simp only [descend,shrink,midpoint,decide_eq_true_eq]
    split <;> dsimp only <;> refine ⟨by omega,by omega,by omega,?_⟩
    all_goals
      intro j hj
      have := hh j hj
      omega

private theorem midpoint_fp : FP midpoint :=
  (FP.id.fst.nadd FP.id.snd).ndiv (.const 2)

private theorem shrink_fp : FP (fun t : Bool × ℕ × ℕ => shrink t.1 t.2) :=
  FP.id.fst.cond (((midpoint_fp.comp FP.id.snd).nadd (.const 1)).pair FP.id.snd.snd)
    (FP.id.snd.fst.pair (midpoint_fp.comp FP.id.snd))

variable {A : Type} [Width A] [HasFuel A] {d : ℕ}

theorem search {n : A → ℕ} {f : A → ℕ} (hn : FP n) (hf : ∀ a, f a ≤ n a)
    (h : DTime d (fun t : A × ℕ => decide (t.2 < f t.1))) : DTime d f := by
  let step (t : A × ℕ × ℕ) := descend (f t.1) t.2
  have hs : DTime d step := (DTime.fp shrink_fp).comp
    ((h.comp (DTime.fp (FP.id.fst.pair (midpoint_fp.comp FP.id.snd)))).pair (DTime.fp FP.id.snd))
  obtain ⟨p,hp⟩ := hn.output
  have hz : DTime d (fun a => (0,n a)) := DTime.fp ((FP.const 0).pair hn)
  have hw (a : A) (k : ℕ) (_ : k ≤ (n a).size) :
      bits ((descend (f a))^[k] (0,n a)) ≤ (p+p).eval (bits a) := by
    obtain ⟨hl,hu,hb,_⟩ := interval (hf a) k
    have hh {j} (hj : j ≤ n a) : j.size ≤ (n a).size :=
      Nat.size_le.mpr (hj.trans_lt (Nat.size_le.mp le_rfl))
    have := hh (hl.trans (hf a))
    have := hh hb
    have he := hp a
    generalize (descend (f a))^[k] (0,n a) = s at *
    rw [show s = (s.1,s.2) from rfl,bits_pair,bits_nat,bits_nat,eval_add]
    rw [bits_nat] at he
    omega
  have hi := DTime.iterate hn.size hz hs (p+p) hw
  apply ((DTime.fp FP.id.fst).comp hi).congr
  intro a
  obtain ⟨hl,hu,_,hd⟩ := interval (hf a) (n a).size
  have hh := hd 0 (by rw [Nat.add_zero]; exact Nat.size_le.mp le_rfl)
  change ((descend (f a))^[(n a).size] (0,n a)).1 = f a
  omega

end PlanarHgas.BitModel.DTime
