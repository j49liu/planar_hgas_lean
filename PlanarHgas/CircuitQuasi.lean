import PlanarHgas.FOQuasiHard
import PlanarHgas.CircuitSubstitution
import PlanarHgas.MajorityLower

/-! Fixed weighted types in the nonuniform model. Every output bit
of the reduction is either a constant or a single input bit. -/

namespace PlanarHgas.Circuits
open Polynomial FixedField

private def literal {n : ℕ} : Wire n → Circuit Empty n
  | .fixed b => .const b
  | .source i => .input i

noncomputable def quasiMap (p q d : ℕ) : BitMap (FixedQuasi.project p q d) where
  arity n := FixedField.size d (FixedQuasi.span p q n)
  bound := (C 128 * (X+1)^4 + C (p+q) + 1) * C (4*(d+1))
  depth := 0
  bit n i := literal (FixedQuasi.wire p q d n i.val)
  length_le n := by
    simpa [FixedField.size,FixedQuasi.span] using Nat.mul_le_mul_right (4*(d+1))
      (Nat.succ_le_succ (Nat.add_le_add_right (pad_le n) (p+q)))
  fits n i := by
    cases FixedQuasi.wire p q d n i.val with
    | fixed => exact .const
    | source => exact .input
  correct w := by
    unfold FixedQuasi.project
    apply congrArg List.ofFn
    funext i
    cases FixedQuasi.wire p q d w.length i.val <;> rfl

theorem qhgas_tc0 (p q δ : ℕ) : TC0 (FixedQuasi.qhgas p q δ) :=
  (FO.qhgas_uniform p q δ).computes

theorem qhgas_classification {p q δ n : ℕ} (hp : Odd p) (hq : Odd q) (hc : p.Coprime q)
    (he : p+q+δ = p*q*n) (hn : Even n) :
    TC0 (FixedQuasi.qhgas p q δ) ∧ TC0Hard (FixedQuasi.qhgas p q δ) ∧
      ¬ AC0 (FixedQuasi.qhgas p q δ) := by
  have hn' : 0 < n := by
    have := hp.pos
    by_contra! h
    rw [show n = 0 by omega,mul_zero] at he
    omega
  have hd : Odd (n-1) := Nat.Even.sub_odd hn' hn odd_one
  have h : Implements (FixedQuasi.qhgas p q δ) (FixedQuasi.project p q (n-1)) false :=
    fun w => (FixedQuasi.project_spec hp hq hc (by rwa [Nat.sub_add_cancel hn']) hd w).symm
  exact ⟨qhgas_tc0 p q δ,(quasiMap p q (n-1)).hard h,
    (quasiMap p q (n-1)).lower h Lower.majority_lower⟩

end PlanarHgas.Circuits
