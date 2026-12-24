import PlanarHgas.FPAlgLcm
import PlanarHgas.SelectDisk

/-! The coefficient-width scan and the root-separation precision formula. -/
namespace PlanarHgas.BitModel
open DenseRat Polynomial

theorem log2_succ (n : ℕ) : n.log2+1 = max 1 n.size := by
  by_cases hn : n = 0
  · subst n; decide
  have hp := Nat.pos_of_ne_zero hn
  rw [max_eq_right (Nat.size_pos.mpr hp)]
  exact le_antisymm ((Nat.log2_lt hn).mpr (Nat.lt_size_self _))
    (Nat.size_le.mpr Nat.lt_log2_self)

theorem emitBits_bound (a : List ℤ) : Slp.Emit.bits a ≤ bits a := by
  induction a with
  | nil => exact le_rfl
  | cons z a ih =>
    rw [Slp.Emit.bits,log2_succ,bits_cons,bits_int]
    omega

theorem emitBits_fp : FP Slp.Emit.bits := by
  let step := fun (x : ℤ) (k : ℕ) => max (max 1 x.natAbs.size) k
  have he (xs : List ℤ) : xs.foldr step 0 = Slp.Emit.bits xs := by
    induction xs with
    | nil => rfl
    | cons z xs ih => rw [List.foldr_cons,ih,Slp.Emit.bits,log2_succ]
  apply (FP.foldr (z := 0) (f := step)
    (((FP.const 1).nmax FP.id.fst.natAbs.nsize).nmax FP.id.snd) (X+1) ?_).congr he
  intro xs
  rw [he,bits_nat,eval_add,eval_X,eval_one]
  exact Nat.add_le_add_right ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (emitBits_bound xs)) _

theorem clog_succ (n : ℕ) : Nat.clog 2 (n+1) = n.size := by
  exact le_antisymm (Nat.clog_le_of_le_pow (Nat.lt_size_self n))
    (Nat.size_le.mpr ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl))

theorem sigma0_fp : FP (fun t : ℕ × ℕ => Newton.sigma0 t.1 t.2) := by
  apply (FP.id.fst.nmul (FP.id.snd.nadd ((FP.const 2).nmul FP.id.fst.nsize))).congr
  simp [Newton.sigma0,clog_succ]

end PlanarHgas.BitModel
