import PlanarHgas.FOPowers
import PlanarHgas.CircuitCarry

/-! Splitting a sum of powers into blocks of logarithmic length. -/

namespace PlanarHgas.Circuits.FO

open BitWords FixedField Finset Arithmetic
open scoped Classical

namespace Powers

private def high (k i e : ℕ) := if k*i ≤ e then 2^(e-k*i) else 0

private def digit (k i e : ℕ) := if e < k*(i+1) then high k i e else 0

private theorem digit_bound (k i e : ℕ) : digit k i e ≤ 2^k := by
  unfold digit high
  rw [Nat.mul_succ]
  split_ifs
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  all_goals exact Nat.zero_le _

private theorem high_split (k i e : ℕ) :
    high k i e = digit k i e + 2^k * high k (i+1) e := by
  by_cases h : e < k*(i+1)
  · simp [digit,h,high,not_le.mpr h]
  have hl := Nat.le_of_not_gt h
  have hp : k*i ≤ e := by rw [Nat.mul_succ] at hl; omega
  simp only [digit,high,if_neg h,if_pos hp,if_pos hl,zero_add,← pow_add]
  rw [Nat.mul_succ] at hl ⊢
  congr 1
  omega

noncomputable def suffix (p : Powers) (w : Word) (k i : ℕ) :=
  ∑ j ∈ range (p.count w), if p.active (w,j) then high k i (p.exponent (w,j)) else 0

noncomputable def chunk (p : Powers) (w : Word) (k i : ℕ) :=
  ∑ j ∈ range (p.count w), if p.active (w,j) then digit k i (p.exponent (w,j)) else 0

theorem split (p : Powers) (w : Word) (k i : ℕ) :
    p.suffix w k i = p.chunk w k i + 2^k * p.suffix w k (i+1) := by
  rw [suffix,chunk,suffix,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : p.active (w,j) <;> simp [h,high_split k i]

theorem chunk_le (p : Powers) (w : Word) (k i : ℕ) : p.chunk w k i ≤ p.count w * 2^k := by
  have h := sum_le_card_nsmul (range (p.count w))
    (fun j => if p.active (w,j) then digit k i (p.exponent (w,j)) else 0)
    (2^k) (fun j _ => by dsimp only; split; exact digit_bound _ _ _; exact Nat.zero_le _)
  simpa only [card_range,smul_eq_mul] using h

theorem last (p : Powers) (w : Word) {k L : ℕ} (hk : 0 < k) (hl : p.limit w ≤ L) :
    p.suffix w k (L+1) = 0 := by
  apply sum_eq_zero
  intro j hj
  have he := ((p.bound w j (mem_range.mp hj)).trans hl).trans_lt
    ((Nat.lt_succ_self L).trans_le (Nat.le_mul_of_pos_left _ hk))
  simp [high,not_le.mpr he]

theorem first (p : Powers) (w : Word) (k : ℕ) : p.suffix w k 0 = p.total w := by
  simp [suffix,high,total,term]

private theorem digit_def {A : Type} {Γ : Context A} {k i e : A → ℕ}
    (hk : Value majority Γ k) (hi : Value majority Γ i) (he : Value majority Γ e)
    (hb : Value majority Γ (fun a => 2^k a)) :
    Value majority Γ (fun a => digit (k a) (i a) (e a)) := by
  obtain ⟨_,ht,hbnd⟩ := hb.bound
  have hv := Value.power ((he.sub (hk.mul hi)).min hk) ht (fun a =>
    (Nat.pow_le_pow_right (by decide) (min_le_right _ _)).trans (hbnd a))
  apply (Value.ite ((he.lt (hk.mul (hi.add (.const 1)))).and ((hk.mul hi).le he))
    hv (.const 0)).congr
  intro a
  unfold digit high
  rw [Nat.mul_succ]
  split_ifs <;> try omega
  rw [min_eq_left (by omega)]

theorem chunk_def (p : Powers) {k : Word → ℕ} (hk : Value majority root k)
    (hb : Value majority root (fun a => 2^k a)) :
    Value majority root.up (fun a => p.chunk a.1 (k a.1) a.2) := by
  unfold chunk
  apply Value.sum p.num.fst hb.fst
  · exact Value.ite p.test.slide (digit_def hk.fst.fst Value.snd.fst p.exp.slide hb.fst.fst)
      (.const 0)
  · intro a j _
    split
    · exact digit_bound _ _ _
    · exact Nat.zero_le _

end Powers

def widthFor (n : ℕ) := n.size + 2

theorem radix_lower (n : ℕ) : 4*n < 2^widthFor n := by
  have ht := Nat.size_le.mp (le_refl n.size)
  rw [widthFor,pow_add]
  omega

theorem radix_def {A : Type} {Γ : Context A} {n : A → ℕ} (hn : Value majority Γ n) :
    Value majority Γ (fun a => 2^widthFor (n a)) := by
  have ⟨_,hb,he⟩ := hn.bound
  apply Value.power (hn.size.add (.const 2)) (((hb.add hb).add (.const 1)).mul (.const 4))
  intro a
  rw [pow_add]
  have := pow_size_bound (n a)
  have := he a
  omega

theorem power_test (p q : Powers) (w : Word) :
    let n := p.count w + q.count w
    let k := widthFor n
    let T := ((2*n : ℕ) : ℤ)
    let B := ((2^k : ℕ) : ℤ)
    let L := p.limit w + q.limit w
    let u (i : ℕ) := (p.chunk w k i : ℤ) - q.chunk w k i
    p.total w > q.total w ↔ ∃ i ≤ L, wins T i (localValue B T (u i) (u (i+1))) ∧
      ∀ j ≤ L, i < j → |localValue B T (u j) (u (j+1))| ≤ T := by
  intro n k T B L u
  let v (i : ℕ) := (p.suffix w k i : ℤ) - q.suffix w k i
  have hk : 0 < k := by unfold k widthFor; omega
  have ht : 0 ≤ T := by positivity
  have hb : 2*T < B := by
    have := radix_lower n
    unfold T B k
    omega
  have hv (i : ℕ) : v i = u i + B * v (i+1) := by
    unfold v u B
    rw [p.split w k i,q.split w k i]
    push_cast
    ring
  have hu (i : ℕ) : |u i| ≤ T * (B-1) := by
    have h₀ : 2 ≤ B := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k from hk)
      unfold B
      omega
    have h₁ : |u i| ≤ (n : ℤ)*B := by
      have hp := (p.chunk_le w k i).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ (q.count w)))
      have hq := (q.chunk_le w k i).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ (p.count w)))
      unfold u n B
      rw [← Nat.cast_mul,abs_le]
      omega
    apply h₁.trans
    unfold T
    push_cast
    nlinarith [Int.natCast_nonneg n]
  have hend : v (L+1) = 0 := by
    unfold v
    rw [p.last w hk (Nat.le_add_right _ _ : p.limit w ≤ L),
      q.last w hk (Nat.le_add_left _ _ : q.limit w ≤ L)]
    simp
  rw [← carry_test ht hb u v hv hu hend]
  simp [v,Powers.first]

end PlanarHgas.Circuits.FO
