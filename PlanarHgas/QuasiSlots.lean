import PlanarHgas.QuasiSize
import Mathlib.Data.Int.GCD

/-!
# Computing the positions of a weighted coefficient list

The extended Euclidean algorithm recovers the two least nonnegative
residues without enumerating a possibly very large weight. The residual
degree is signed so a component with no admissible monomials has no
coefficient slots.
-/

namespace PlanarHgas.Quasi.Input

variable {p q k a b d : ℕ}

def offset (p q k : ℕ) : ℕ := (((k:ℤ) * p.gcdA q) % q).toNat

def residualDegree (p q k : ℕ) : ℤ :=
  ((k:ℤ) - ↑(p * offset p q k + q * offset q p k)) / ↑(p*q)

def slots (p q k : ℕ) : ℕ := (residualDegree p q k + 1).toNat

private theorem offset_mod (hc : p.Coprime q) (ha : a < q)
    (h : (a:ℤ)*p ≡ k [ZMOD q]) : offset p q k = a := by
  have hg := Nat.gcd_eq_gcd_ab p q
  rw [hc.gcd_eq_one, Nat.cast_one] at hg
  obtain ⟨z,hz⟩ := h.dvd
  have he : (a:ℤ) ≡ (k:ℤ)*p.gcdA q [ZMOD q] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨z*p.gcdA q - a*p.gcdB q, ?_⟩
    linear_combination (p.gcdA q) * hz - (a:ℤ) * hg
  unfold offset
  rw [← show (a:ℤ) % q = (k:ℤ)*p.gcdA q % q from he,
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha), Int.toNat_natCast]

theorem offsets (hc : p.Coprime q) (ha : a < q) (hb : b < p)
    (hk : ((p*a + q*b : ℕ):ℤ) ≡ k [ZMOD ↑(p*q)]) :
    offset p q k = a ∧ offset q p k = b := by
  obtain ⟨z,hz⟩ := hk.dvd
  push_cast at hz
  constructor
  · apply offset_mod hc ha
    exact Int.modEq_iff_dvd.mpr ⟨b + p*z, by linear_combination hz⟩
  · apply offset_mod hc.symm hb
    exact Int.modEq_iff_dvd.mpr ⟨a + q*z, by linear_combination hz⟩

theorem offset_spec (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (k : ℕ) :
    offset p q k < q ∧ offset q p k < p ∧
    (k:ℤ) = ↑(p*offset p q k + q*offset q p k) + ↑(p*q) * residualDegree p q k := by
  obtain ⟨r,hr,_⟩ := residues hp hq hc k
  obtain ⟨ha,hb⟩ := offsets hc r.1.isLt r.2.isLt hr
  rw [residualDegree,ha,hb,mul_comm _ (_ / _), Int.ediv_mul_cancel hr.dvd, add_sub_cancel]
  exact ⟨r.1.isLt,r.2.isLt,rfl⟩

theorem slots_count (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (k : ℕ) :
    Nat.card (Positions p q ↑k) = slots p q k := by
  obtain ⟨ha,hb,he⟩ := offset_spec hp hq hc k
  rw [← Nat.card_congr (positionsEquiv hp hq hc ha hb he), Nat.card_fin]
  rfl

theorem slots_of_weight (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (ha : a < q) (hb : b < p) (hk : k = p*a + q*b + p*q*d) :
    offset p q k = a ∧ offset q p k = b ∧ slots p q k = d+1 := by
  have h : ((p*a + q*b : ℕ):ℤ) ≡ k [ZMOD ↑(p*q)] := by
    rw [hk, Nat.cast_add _ (_*d), Nat.cast_mul (p*q), Int.left_modEq_add_iff]
    exact dvd_mul_right _ _
  obtain ⟨hu,hv⟩ := offsets hc ha hb h
  refine ⟨hu,hv,?_⟩
  rw [slots, residualDegree, hu,hv,hk, Nat.cast_add _ (_*d), add_sub_cancel_left,
    Nat.cast_mul (p*q), Int.mul_ediv_cancel_left _ (by positivity)]
  omega

theorem position_weight (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hs : slots p q k = d+1) (i : Fin (d+1)) :
    p * (offset p q k + q*(d-i.val)) + q * (offset q p k + p*i.val) = k := by
  obtain ⟨_,_,he⟩ := offset_spec hp hq hc k
  have hd : residualDegree p q k = (d:ℤ) := by unfold slots at hs; omega
  rw [hd] at he
  have hk : k = p * offset p q k + q * offset q p k + p*q*d := by exact_mod_cast he
  calc
    _ = p * offset p q k + q * offset q p k + p*q*(d-i.val + i.val) := by ring
    _ = k := by rw [Nat.sub_add_cancel (by omega), ← hk]

end PlanarHgas.Quasi.Input
