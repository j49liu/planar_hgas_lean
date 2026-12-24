import PlanarHgas.QuasiPullback

/-! Coefficient positions in the quasi-homogeneous input of Section 8. -/

namespace PlanarHgas.Quasi

variable {p q a b : ℕ} {k d : ℤ}

-- The residual degree may be negative. In that case there are no positions.
abbrev Positions (p q : ℕ) (k : ℤ) :=
  {e : ℕ × ℕ // ((p * e.1 + q * e.2 : ℕ) : ℤ) = k}

/-- Position i has exponent pair (a + qi, b + p(d−i)), in the order of
increasing x exponent. The number of positions is max(0,d+1). -/
def positionsEquiv (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (ha : a < q) (hb : b < p) (hd : k = ↑(p * a + q * b) + ↑(p * q) * d) :
    Fin (d + 1).toNat ≃ Positions p q k := by
  have hk : ((p * a + q * b : ℕ) : ℤ) ≡ k [ZMOD ↑(p * q)] := by
    rw [hd, Int.left_modEq_add_iff]
    exact dvd_mul_right _ _
  have hdeg (e : Positions p q k) : ((e.val.1 / q + e.val.2 / p : ℕ) : ℤ) = d := by
    have h := (exponents hp hq hc ha hb hk e.property).2.2.1
    have he := add_left_cancel (h.symm.trans hd)
    rw [Nat.cast_mul (p * q)] at he
    exact mul_left_cancel₀ (by positivity : (↑(p * q) : ℤ) ≠ 0) he
  refine
    { toFun := fun i => ⟨(a + q * i.val, b + p * (d.toNat - i.val)), ?_⟩
      invFun := fun e => ⟨e.val.1 / q, by
        rw [← hdeg e, ← Nat.cast_one, ← Nat.cast_add, Int.toNat_natCast]
        exact Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
      left_inv := ?_
      right_inv := ?_ }
  · dsimp
    have h : ((d.toNat - i.val : ℕ) : ℤ) = d - i.val := by omega
    rw [hd]
    push_cast
    rw [h]
    ring
  · intro i
    apply Fin.ext
    dsimp
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt ha, zero_add]
  · intro e
    obtain ⟨hi, hj, _⟩ := exponents hp hq hc ha hb hk e.property
    have h : d.toNat = e.val.1 / q + e.val.2 / p := by rw [← hdeg e, Int.toNat_natCast]
    apply Subtype.ext
    apply Prod.ext
    · exact hi.symm
    · dsimp
      rw [h, Nat.add_sub_cancel_left]
      exact hj.symm

theorem positions_count (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (ha : a < q) (hb : b < p) (hk : ((p * a + q * b : ℕ) : ℤ) ≡ k [ZMOD ↑(p * q)]) :
    let d := (k - ↑(p * a + q * b)) / ↑(p * q)
    Nonempty (Fin (d + 1).toNat ≃ Positions p q k) ∧ k < ↑(p * q) * (d + 2) := by
  intro d
  have hd : k = ↑(p * a + q * b) + ↑(p * q) * d := by
    unfold d
    rw [mul_comm _ (_ / _), Int.ediv_mul_cancel hk.dvd, add_sub_cancel]
  refine ⟨⟨positionsEquiv hp hq hc ha hb hd⟩, ?_⟩
  have h₁ : ((p * a : ℕ) : ℤ) < ↑(p * q) := by exact_mod_cast Nat.mul_lt_mul_of_pos_left ha hp
  have h₂ : ((q * b : ℕ) : ℤ) < ↑(p * q) := by
    rw [Nat.mul_comm p q]
    exact_mod_cast Nat.mul_lt_mul_of_pos_left hb hq
  rw [Nat.cast_add] at hd
  linarith only [hd, h₁, h₂]

end PlanarHgas.Quasi
