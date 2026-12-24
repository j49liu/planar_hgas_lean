import PlanarHgas.DArithmetic
import PlanarHgas.CHSign
import Mathlib.FieldTheory.Finite.Basic

/-! Each summand in the truncated CRT sum can be computed from the
residues of the cofactor and output, even for a shift given in binary. -/

namespace PlanarHgas.CHR
open BitModel

def term (u : (ℕ × ℕ) × ℕ × ℕ × ℕ) : ℕ :=
  32 * u.1.1 * ((u.2.1 ^ (u.1.2 - 2) % max u.1.2 1 * u.2.2.1 *
    (2 ^ u.2.2.2 % max u.1.2 1)) % u.1.2) / u.1.2

theorem term_fp : FP term := by
  have hp : FP (fun u : (ℕ × ℕ) × ℕ × ℕ × ℕ => u.1.2) := FP.id.fst.snd
  have inv := powMod_fp.comp (FP.id.snd.fst.pair ((hp.nsub (.const 2)).pair hp))
  have pow := powMod_fp.comp ((FP.const 2).pair (FP.id.snd.snd.snd.pair hp))
  exact (((FP.const 32).nmul FP.id.fst.fst).nmul
    (((inv.nmul FP.id.snd.snd.fst).nmul pow).nmod hp)).ndiv hp

theorem term_eq {N p : ℕ} (hp : p ∈ N.primesLE) (x : ℤ) (j : ℕ) :
    term ((N,p),other N p % p,(x % (p:ℤ)).toNat,j) = portion N p (scaled x j) := by
  have prime := Nat.prime_of_mem_primesLE hp
  have pos := prime.pos
  let y := other N p % p
  let b := (x % (p:ℤ)).toNat
  let z := y ^ (p - 2) % p * b * (2 ^ j % p)
  have hy : y ≡ other N p [MOD p] := Nat.mod_modEq _ _
  have hf := Nat.ModEq.pow_card_sub_one_eq_one prime (other_coprime hp).symm
  rw [show p - 1 = p - 2 + 1 by have := prime.two_le; omega, pow_succ'] at hf
  have hi : y * (y ^ (p - 2) % p) ≡ 1 [MOD p] :=
    (hy.mul ((Nat.mod_modEq _ _).trans (hy.pow _))).trans hf
  have hi' : ((y * (y ^ (p - 2) % p) : ℕ) : ℤ) ≡ (1:ℤ) [ZMOD p] := by
    simpa only [Nat.cast_one] using Int.natCast_modEq_iff.mpr hi
  have hx : (b:ℤ) ≡ x [ZMOD p] := by
    unfold b
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.mod_modEq _ _
  have h₂ : ((2 ^ j % p : ℕ):ℤ) ≡ (2:ℤ) ^ j [ZMOD p] := by
    rw [Int.natCast_emod, Nat.cast_pow, Nat.cast_ofNat]
    exact Int.mod_modEq _ _
  have hw : z % p = weight N p (scaled x j) := by
    refine (weight_iff hp _ _).mpr ⟨Nat.mod_lt _ pos,?_⟩
    have hm : (↑(z % p):ℤ) ≡ z [ZMOD p] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
    apply (hm.mul_left (y:ℤ)).trans
    simpa only [z,scaled,Nat.cast_mul,one_mul,mul_assoc] using (hi'.mul hx).mul h₂
  simp only [term,max_eq_left (show 1 ≤ p from pos),portion]
  rw [← hw]

end PlanarHgas.CHR
