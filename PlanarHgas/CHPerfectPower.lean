import PlanarHgas.CHOrderedCount

/-! Recognition of perfect powers by a binary search for each exponent
less than the bit length. The search keeps both endpoints bounded. -/
namespace PlanarHgas.BitModel
open Polynomial

namespace Powers

def step (t u : ℕ × ℕ) : ℕ × ℕ :=
  let mid := (u.1+u.2)/2
  if mid ^ min t.2 t.1.size ≤ t.1 then (mid,u.2) else (u.1,mid)

def search (t : ℕ × ℕ) := (step t)^[t.1.size] (0,t.1+1)

theorem step_fp : FP (fun x : (ℕ × ℕ) × (ℕ × ℕ) => step x.1 x.2) := by
  have h := FP.id (A := (ℕ × ℕ) × (ℕ × ℕ))
  have hm := (h.snd.fst.nadd h.snd.snd).ndiv (.const 2)
  have hp := hm.npow (Small.cap h.fst.snd h.fst.fst.size)
  apply ((hp.nle h.fst.fst).cond (hm.pair h.snd.snd) (h.snd.fst.pair hm)).congr
  simp [step]

private theorem size_bound {n m : ℕ} (h : m ≤ n+1) : m.size ≤ n.size+1 := by
  have hn := Nat.size_le.mp (le_refl n.size)
  rw [Nat.size_le,pow_succ]
  omega

private theorem endpoints (t : ℕ × ℕ) (k : ℕ) :
    let u := (step t)^[k] (0,t.1+1)
    u.1 ≤ t.1+1 ∧ u.2 ≤ t.1+1 := by
  induction k with
  | zero => exact ⟨Nat.zero_le _,le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [step] at *
    split <;> dsimp only <;> omega

theorem search_fp : FP search := by
  have h := FP.id (A := ℕ × ℕ)
  apply h.fst.size.fp.iterate ((FP.const 0).pair (h.fst.nadd (.const 1))) step_fp
    X (C 2*(X+C 2))
  · rintro ⟨m,n⟩
    simp only [eval_X,bits_pair,bits_nat]
    omega
  intro t k _
  have ht : t.1.size ≤ bits t := (Nat.le_add_right _ 1).trans (Nat.le_add_right _ _)
  obtain ⟨h₁,h₂⟩ := endpoints t k
  have he := size_bound h₁
  have he' := size_bound h₂
  change bits ((step t)^[k] (0,t.1+1)) ≤ _
  change bits (((step t)^[k] (0,t.1+1)).1,((step t)^[k] (0,t.1+1)).2) ≤ _
  simp only [bits_pair,bits_nat,eval_mul,eval_add,eval_C,eval_X]
  omega

private theorem find {n a d : ℕ} (hd : 0 < d) (hd' : d ≤ n.size) (he : a^d = n)
    (k : ℕ) (u : ℕ × ℕ) (hl : u.1 ≤ a) (hr : a < u.2) (hw : u.2 ≤ u.1+2^k) :
    ((step (n,d))^[k] u).1 = a := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero] at hw
    change u.1 = a
    omega
  | succ k ih =>
    rw [pow_succ] at hw
    rw [Function.iterate_succ_apply]
    dsimp only [step]
    rw [min_eq_left hd']
    split
    · next h =>
        have hle : (u.1+u.2)/2 ≤ a := by
          by_contra! h'
          exact (Nat.pow_lt_pow_left h' hd.ne').not_ge (h.trans_eq he.symm)
        apply ih ((u.1+u.2)/2,u.2) hle hr
        dsimp only
        omega
    · next h =>
        have hlt : a < (u.1+u.2)/2 := by
          by_contra! h'
          exact h ((Nat.pow_le_pow_left h' d).trans_eq he)
        apply ih (u.1,(u.1+u.2)/2) hl hlt
        dsimp only
        omega

def candidate (t : ℕ × ℕ) : Bool :=
  decide (2 ≤ t.2) && decide ((search t).1 ^ min t.2 t.1.size = t.1)

theorem candidate_fp : FP candidate :=
  ((FP.const 2).nle FP.id.snd).and
    ((search_fp.fst.npow (Small.cap FP.id.snd FP.id.fst.size)).neq FP.id.fst)

def test (n : ℕ) := (List.range n.size).any (fun d => candidate (n,d))

theorem test_fp : FP test := FP.id.size.rangeList.anyWith candidate_fp

theorem test_spec {n : ℕ} (hn : 2 ≤ n) :
    test n = true ↔ ∃ a k : ℕ, 2 ≤ k ∧ a^k = n := by
  simp only [test,List.any_eq_true,List.mem_range,candidate,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨d,hd,hd',he⟩
    rw [min_eq_left hd.le] at he
    exact ⟨_,_,hd',he⟩
  · rintro ⟨a,d,hd,he⟩
    have ha : 2 ≤ a := by
      by_contra! h
      have h' := Nat.pow_le_pow_left (show a ≤ 1 by omega) d
      rw [one_pow,he] at h'
      omega
    have hd' : d < n.size := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (((Nat.pow_le_pow_left ha d).trans_eq he).trans_lt (Nat.size_le.mp le_rfl))
    refine ⟨d,hd',hd,?_⟩
    have h₀ : a ≤ n := (Nat.le_self_pow (by omega : d ≠ 0) a).trans_eq he
    have hs := find (by omega : 0 < d) hd'.le he n.size (0,n+1) (Nat.zero_le _)
      (Nat.lt_succ_of_le h₀) (by simpa using (Nat.size_le.mp (le_refl n.size)))
    change ((step (n,d))^[n.size] (0,n+1)).1 ^ min d n.size = n
    rw [min_eq_left hd'.le,hs,he]

end Powers

theorem perfectPower_fp : ∃ f : ℕ → Bool, FP f ∧
    ∀ n, 2 ≤ n → (f n = true ↔ ∃ a k : ℕ, 2 ≤ k ∧ a^k = n) :=
  ⟨_,Powers.test_fp,fun _ => Powers.test_spec⟩
end PlanarHgas.BitModel
