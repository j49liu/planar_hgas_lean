import PlanarHgas.StackGcd
import PlanarHgas.StackInt
import Mathlib.Data.Rat.Defs

/-! Rational arithmetic over binary words. All fractions are normalized
using Euclidean division, including the totalized case of zero denominator. -/
namespace PlanarHgas.Stack
open BitWords

variable {A : Type} {u : A → Word} {f g : A → ℤ} {p : A → ℚ}

theorem Computes.intSign (hf : Computes u (fun a => int (f a))) :
    Computes u (fun a => int (f a).sign) := by
  apply (hf.sign.cond (.const (int (-1)))
    (hf.natAbs.isZero.cond (.const (int 0)) (.const (int 1)))).congr
  intro a
  rcases lt_trichotomy (f a) 0 with h|h|h
  · simp [h,Int.sign_eq_neg_one_of_neg h]
  · simp [h]
  · simp [h.not_gt,h.ne',Int.sign_eq_one_of_pos h]

theorem Computes.divInt (hf : Computes u (fun a => int (f a)))
    (hg : Computes u (fun a => int (g a))) :
    Computes u (fun a => rat (Rat.divInt (f a) (g a))) := by
  have hd := hg.natAbs.gcd hf.natAbs
  have hn := (hg.intSign.imul hf).idiv hd.ofNat
  have he := hg.natAbs.isZero.cond (.const (1:ℕ).bits) (hg.natAbs.ndiv hd)
  apply (hn.pair he).congr
  intro a
  simp only [rat,Rat.num_divInt,Rat.den_divInt,Int.gcd,decide_eq_true_eq,
    Int.natAbs_eq_zero]
  split <;> rfl

theorem Computes.qnum (hp : Computes u (fun a => rat (p a))) :
    Computes u (fun a => int (p a).num) := hp.fst

theorem Computes.qden (hp : Computes u (fun a => rat (p a))) :
    Computes u (fun a => int ((p a).den:ℤ)) := hp.snd.ofNat

def twoQ (t : ℚ × ℚ) := pair (rat t.1) (rat t.2)

theorem lhs : Computes twoQ (fun t => rat t.1) := Computes.id.fst
theorem rhs : Computes twoQ (fun t => rat t.2) := Computes.id.snd

theorem qadd : Computes (fun t : ℚ × ℚ => pair (rat t.1) (rat t.2))
    (fun t => rat (t.1+t.2)) := by
  have n := (lhs.qnum.imul rhs.qden).iadd (rhs.qnum.imul lhs.qden)
  apply (n.divInt (lhs.qden.imul rhs.qden)).congr
  rintro ⟨x,y⟩
  have hx : (x.den:ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hy : (y.den:ℤ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  rw [← Rat.divInt_add_divInt _ _ hx hy,Rat.num_divInt_den,Rat.num_divInt_den]

theorem qmul : Computes (fun t : ℚ × ℚ => pair (rat t.1) (rat t.2))
    (fun t => rat (t.1*t.2)) := by
  apply ((lhs.qnum.imul rhs.qnum).divInt (lhs.qden.imul rhs.qden)).congr
  intro t
  rw [← Rat.divInt_mul_divInt,Rat.num_divInt_den,Rat.num_divInt_den]

theorem qdiv : Computes (fun t : ℚ × ℚ => pair (rat t.1) (rat t.2))
    (fun t => rat (t.1/t.2)) := by
  apply ((lhs.qnum.imul rhs.qden).divInt (lhs.qden.imul rhs.qnum)).congr
  intro t
  rw [← Rat.divInt_mul_divInt,Rat.num_divInt_den,← Rat.inv_divInt,Rat.num_divInt_den]
  rfl

theorem qlt : Computes (fun t : ℚ × ℚ => pair (rat t.1) (rat t.2))
    (fun t => [decide (t.1 < t.2)]) := by
  apply ((lhs.qnum.imul rhs.qden).ilt (rhs.qnum.imul lhs.qden)).congr
  simp [Rat.lt_iff]

end PlanarHgas.Stack
