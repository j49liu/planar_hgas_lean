import PlanarHgas.FOResidue
import Mathlib.NumberTheory.Chebyshev

/-! Recover multiplication from small modular products. The lcm of
the moduli exceeds both sides of the candidate equation. The range
ends at twice the sum of the operand and result bit lengths plus eight.
This includes the empty binary expansion of zero. -/

namespace PlanarHgas.Circuits.FO

private theorem lcm_lower {k : ℕ} (hk : 4 ≤ k) : 2^k ≤ Nat.lcmUpto (k+k) := by
  have he : k+k+1 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have ht := Chebyshev.two_pow_le_mul_lcmUpto (k+k)
  rw [pow_add] at ht
  exact le_of_mul_le_mul_left (ht.trans (Nat.mul_le_mul_right _ he))
    (show 0 < 2^k by positivity)

private theorem moduli_unique {k a b : ℕ} (ha : a < 2^k) (hb : b < 2^k) (hk : 4 ≤ k)
    (h : ∀ i ≤ k+k, 1 < i → a%i = b%i) : a = b := by
  have hi := lcm_lower hk
  have hm (u v : ℕ) (hu : u ≤ v) (he : ∀ i ≤ k+k, 1 < i → u%i = v%i) :
      u ≡ v [MOD Nat.lcmUpto (k+k)] := by
    apply (Nat.modEq_iff_dvd' hu).mpr
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hl,hg⟩ := Finset.mem_Icc.mp hi
    change i ∣ _
    rcases hl.eq_or_lt with h₀|h₀
    · rw [← h₀]
      exact one_dvd _
    · exact (Nat.modEq_iff_dvd' hu).mp (he i hg h₀)
  have hd : a ≡ b [MOD Nat.lcmUpto (k+k)] := by
    rcases le_total a b with h₀|h₀
    · exact hm a b h₀ h
    · exact (hm b a h₀ (fun i hi hl => (h i hi hl).symm)).symm
  exact hd.eq_of_lt_of_lt (ha.trans_le hi) (hb.trans_le hi)

private def span (x y z : ℕ) := x.size + y.size + z.size + 4

private theorem span_iff (x y z : ℕ) :
    (∀ i ≤ span x y z + span x y z, 1 < i → z%i = (x*y)%i) ↔ z = x*y := by
  constructor
  · apply moduli_unique
    · exact Nat.size_le.mp (by unfold span; omega)
    · have hx := Nat.size_le.mp (le_refl x.size)
      have hy := Nat.size_le.mp (le_refl y.size)
      have ht := Nat.mul_lt_mul_of_lt_of_lt hx hy
      rw [← pow_add] at ht
      exact ht.trans_le (Nat.pow_le_pow_right (by decide) (by unfold span; omega))
    · unfold span; omega
  · intro h
    rw [h]
    exact fun _ _ _ => rfl

variable {A : Type} {Γ : Context A} {O : Language} {x y z : A → ℕ}

private theorem span_small (hx : Value O Γ x) (hy : Value O Γ y) (hz : Value O Γ z) :
    Small Γ.up (fun a => min a.2 (span (x a.1) (y a.1) (z a.1) +
      span (x a.1) (y a.1) (z a.1))) := by
  have he {f} (h : Value O Γ f) : ∃ b, Term Γ b ∧ ∀ a, 2^(f a).size ≤ b a := by
    obtain ⟨_,hb,ht⟩ := h.bound
    exact ⟨_,(hb.add hb).add (.const 1),fun a => (pow_size_bound _).trans
      (Nat.add_le_add_right (Nat.add_le_add (ht a) (ht a)) _)⟩
  obtain ⟨u,bx,ex⟩ := he hx
  obtain ⟨v,by',ey⟩ := he hy
  obtain ⟨w,bz,ez⟩ := he hz
  have hb := ((bx.mul by').mul bz).mul (.const (2^4))
  refine ⟨_,(((hb.mul hb).mul (.const 2)).pow 64).fst,?_⟩
  rintro ⟨a,i⟩
  dsimp
  let k := span (x a) (y a) (z a)
  have hk : 2^k ≤ u a * v a * w a * 2^4 := by
    unfold k span
    rw [pow_add,pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (ex a) (ey a)) (ez a))
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right 64 (Nat.succ_le_succ (min_le_right i (k+k))))
  rw [pow_mul 2 (k+k).succ,pow_succ 2 (k+k),pow_add] at hu
  rw [mul_comm 64]
  exact hu.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul hk hk)) _)

private theorem span_min (x y z : ℕ) :
    (∀ i ≤ span x y z + span x y z,
      let m := min i (span x y z + span x y z)
      1 < m → z%m = (x*y)%m) ↔ z = x*y := by
  rw [← span_iff]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [min_eq_left hi]

private theorem moduli_def {b : A → ℕ} (hx : Value O Γ x) (hy : Value O Γ y)
    (hz : Value O Γ z) (hb : Value O Γ b)
    (hs : Small Γ.up (fun a => min a.2 (b a.1))) :
    Bare O Γ (fun a => ∀ i ≤ b a, let m := min i (b a); 1 < m → z a % m = (x a * y a) % m) :=
  hb.all (P := fun a i =>
    let m := min i (b a)
    1 < m → z a % m = (x a * y a) % m)
    (product_mod_def hx.fst hy.fst (Value.snd.min hb.fst) hz.fst hs)

private theorem product_def (hx : Value O Γ x) (hy : Value O Γ y) (hz : Value O Γ z) :
    Bare O Γ (fun a => z a = x a * y a) := by
  have hs : Value O Γ (fun a => span (x a) (y a) (z a)) := by
    unfold span
    exact ((hx.size.add hy.size).add hz.size).add (.const 4)
  exact (moduli_def hx hy hz (hs.add hs) (span_small hx hy hz)).congr
    (fun a => span_min (x a) (y a) (z a))

theorem Value.mul (hx : Value O Γ x) (hy : Value O Γ y) :
    Value O Γ (fun a => x a * y a) := by
  have ⟨_,bx,ex⟩ := hx.bound
  have ⟨_,by',ey⟩ := hy.bound
  exact ⟨⟨_,bx.mul by',fun a => Nat.mul_le_mul (ex a) (ey a)⟩,
    product_def hx.fst hy.fst .snd⟩

end PlanarHgas.Circuits.FO
