import PlanarHgas.BitPrograms
import PlanarHgas.RatSize

/-!
# Binary scalar operations

`FP.intWord`, `FP.readInt`, `FP.natWord`, `FP.readNat`, `FP.magnitude` and
`FP.readRat` apply directly to their conversions, with the last one
taking a pair of words. Arithmetic combines existing programs. For
instance `hf.iadd hg` adds two integer outputs. The names are
`iadd isub imul idiv imod ilt ile ieq ineg sign natAbs incl`,
`nadd nsub nmul ndiv nmod nlt nle neq toInt` and
`qadd qsub qmul qdiv qlt qle qeq qneg qinv num den`.
-/
namespace PlanarHgas.BitModel

open BitWords Subdivision Polynomial

@[simp] theorem bits_bool (x : Bool) : bits x = 1 := rfl
theorem bits_nat (x : ℕ) : bits x = x.size + 1 := rfl
theorem bits_int (x : ℤ) : bits x = x.natAbs.size + 2 := rfl
theorem bits_rat (x : ℚ) : bits x = x.num.natAbs.size + 2 + (x.den.size + 2) := by
  change x.num.natAbs.size + 2 + ((Int.natAbs (x.den:ℤ)).size + 2) = _
  rw [Int.natAbs_natCast]

theorem sized_bits (x : ℚ) : Sized (bits x) x := by
  rw [bits_rat]
  constructor <;> omega

theorem bits_sized {x : ℚ} {B : ℕ} (h : Sized B x) : bits x ≤ 2*B+4 := by
  rw [bits_rat]
  obtain ⟨_,_⟩ := h
  omega

namespace FP
variable {A : Type} [Width A]

private theorem linear {B D : Type} [Width B] [Width D] {f : B → D}
    (hf : Primitive f) (h : ∀ b, bits (f b) ≤ 2*bits b+8) : FP f :=
  .basic hf (C 2 * X + C 8) (by simpa using h)

private theorem boolNeg {f : A → Bool} (hf : FP f) : FP (fun a => !(f a)) :=
  (linear .neg (by simp)).comp hf

private theorem le_from_lt {D : Type} [LinearOrder D] {f g : A → D}
    (h : FP (fun a => decide (g a < f a))) : FP (fun a => decide (f a ≤ g a)) :=
  (boolNeg h).congr (fun a => by
    rcases lt_or_ge (g a) (f a) with h₁|h₁
    · simp [h₁,not_le.mpr h₁]
    · simp [h₁,not_lt.mpr h₁])

private theorem eq_from_le {D : Type} [LinearOrder D] {f g : A → D}
    (h : FP (fun a => decide (f a ≤ g a))) (h' : FP (fun a => decide (g a ≤ f a))) :
    FP (fun a => decide (f a = g a)) := by
  apply (h.cond h' (.const false)).congr
  intro a
  rcases lt_trichotomy (f a) (g a) with h₁|h₁|h₁
  · simp [h₁.le,h₁.ne,not_le.mpr h₁]
  · simp [h₁]
  · simp [not_le.mpr h₁,h₁.ne']

theorem signed {b : A → Bool} {n : A → ℕ} (hb : FP b) (hn : FP n) :
    FP (fun a => if b a then -(n a:ℤ) else (n a:ℤ)) := by
  have h : FP (fun u : Bool × ℕ => if u.1 then -(u.2:ℤ) else (u.2:ℤ)) := by
    apply linear .int
    rintro ⟨b,n⟩
    cases b <;> simp [bits_int,bits_nat] <;> omega
  exact h.comp (hb.pair hn)

section Integer
variable {f g : A → ℤ}

theorem sign (hf : FP f) : FP (fun a => decide (f a < 0)) :=
  (linear .sign (by simp)).comp hf

theorem natAbs (hf : FP f) : FP (fun a => (f a).natAbs) :=
  (linear .abs (by intro z; rw [bits_nat,bits_int]; omega)).comp hf

theorem incl (hf : FP f) : FP (fun a => (f a:ℚ)) :=
  (linear .incl (by intro z; simp [bits_rat,bits_int]; omega)).comp hf

private theorem int_sum_size (x y z : ℤ) (h : z.natAbs ≤ x.natAbs + y.natAbs) :
    bits z ≤ 2*bits (x,y)+8 := by
  have hs : z.natAbs.size ≤ x.natAbs.size + y.natAbs.size + 1 := by
    rw [Nat.size_le,pow_succ,mul_two]
    apply h.trans_lt
    exact Nat.add_lt_add
      (Nat.size_le.mp (Nat.le_add_right x.natAbs.size y.natAbs.size))
      (Nat.size_le.mp (Nat.le_add_left y.natAbs.size x.natAbs.size))
  rw [bits_pair,bits_int,bits_int,bits_int]
  omega

theorem iadd (hf : FP f) (hg : FP g) : FP (fun a => f a + g a) :=
  (linear .iadd (fun ⟨x,y⟩ => int_sum_size x y _ (Int.natAbs_add_le x y))).comp (hf.pair hg)

theorem isub (hf : FP f) (hg : FP g) : FP (fun a => f a - g a) :=
  (linear .isub (fun ⟨x,y⟩ => int_sum_size x y _ (by
    simpa only [sub_eq_add_neg,Int.natAbs_neg] using Int.natAbs_add_le x (-y)))).comp (hf.pair hg)

theorem ineg (hf : FP f) : FP (fun a => -f a) :=
  ((FP.const 0).isub hf).congr (by simp)

theorem imul (hf : FP f) (hg : FP g) : FP (fun a => f a * g a) := by
  refine (linear .imul ?_).comp (hf.pair hg)
  rintro ⟨x,y⟩
  have h : (x*y).natAbs.size ≤ x.natAbs.size + y.natAbs.size := by
    rw [Int.natAbs_mul,Nat.size_le,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp le_rfl) (Nat.size_le.mp le_rfl)
  simp only [bits_int,bits_pair]
  omega

theorem idiv (hf : FP f) (hg : FP g) : FP (fun a => f a / g a) := by
  refine (linear .idiv ?_).comp (hf.pair hg)
  rintro ⟨x,y⟩
  have h := Nat.size_le_size (Int.natAbs_ediv_le_natAbs x y)
  simp only [bits_int,bits_pair]
  omega

theorem imod (hf : FP f) (hg : FP g) : FP (fun a => f a % g a) :=
  (hf.isub (hg.imul (hf.idiv hg))).congr (fun a => (Int.emod_def (f a) (g a)).symm)

theorem ilt (hf : FP f) (hg : FP g) : FP (fun a => decide (f a < g a)) :=
  (linear .ilt (by simp)).comp (hf.pair hg)

theorem ile (hf : FP f) (hg : FP g) : FP (fun a => decide (f a ≤ g a)) :=
  le_from_lt (hg.ilt hf)

theorem ieq (hf : FP f) (hg : FP g) : FP (fun a => decide (f a = g a)) :=
  eq_from_le (hf.ile hg) (hg.ile hf)

theorem toNat (hf : FP f) : FP (fun a => (f a).toNat) := by
  apply (hf.sign.cond (.const 0) hf.natAbs).congr
  intro a
  split <;> simp_all only [decide_eq_true_eq] <;> omega

end Integer

section Rational
variable {f g : A → ℚ}

theorem num (hf : FP f) : FP (fun a => (f a).num) :=
  (linear .num (by intro x; rw [bits_rat,bits_int]; omega)).comp hf

theorem den (hf : FP f) : FP (fun a => (f a).den) :=
  (linear .den (by intro x; rw [bits_rat,bits_nat]; omega)).comp hf

theorem qadd (hf : FP f) (hg : FP g) : FP (fun a => f a + g a) := by
  refine (linear .qadd ?_).comp (hf.pair hg)
  rintro ⟨x,y⟩
  apply (bits_sized ((sized_bits x).add (sized_bits y))).trans
  rw [bits_pair]
  omega

theorem qmul (hf : FP f) (hg : FP g) : FP (fun a => f a * g a) := by
  refine (linear .qmul ?_).comp (hf.pair hg)
  rintro ⟨x,y⟩
  apply (bits_sized ((sized_bits x).mul (sized_bits y))).trans
  rw [bits_pair]
  omega

theorem qdiv (hf : FP f) (hg : FP g) : FP (fun a => f a / g a) := by
  refine (linear .qdiv ?_).comp (hf.pair hg)
  rintro ⟨x,y⟩
  apply (bits_sized ((sized_bits x).div (sized_bits y))).trans
  rw [bits_pair]
  omega

theorem qneg (hf : FP f) : FP (fun a => -f a) :=
  ((FP.const (-1)).qmul hf).congr (by simp)

theorem qsub (hf : FP f) (hg : FP g) : FP (fun a => f a - g a) :=
  (hf.qadd hg.qneg).congr (fun _ => (sub_eq_add_neg _ _).symm)

theorem qinv (hf : FP f) : FP (fun a => (f a)⁻¹) :=
  ((FP.const 1).qdiv hf).congr (by simp)

theorem qlt (hf : FP f) (hg : FP g) : FP (fun a => decide (f a < g a)) :=
  (linear .qlt (by simp)).comp (hf.pair hg)

theorem qle (hf : FP f) (hg : FP g) : FP (fun a => decide (f a ≤ g a)) :=
  le_from_lt (hg.qlt hf)

theorem qeq (hf : FP f) (hg : FP g) : FP (fun a => decide (f a = g a)) :=
  eq_from_le (hf.qle hg) (hg.qle hf)

end Rational

section Natural
variable {f g : A → ℕ}

theorem toInt (hf : FP f) : FP (fun a => (f a:ℤ)) :=
  ((FP.const false).signed hf).congr (fun _ => rfl)

theorem toRat (hf : FP f) : FP (fun a => (f a:ℚ)) :=
  hf.toInt.incl.congr (by simp)

theorem nadd (hf : FP f) (hg : FP g) : FP (fun a => f a + g a) :=
  (hf.toInt.iadd hg.toInt).toNat.congr (fun _ => by omega)

theorem nsub (hf : FP f) (hg : FP g) : FP (fun a => f a - g a) :=
  (hf.toInt.isub hg.toInt).toNat.congr (fun _ => by omega)

theorem nmul (hf : FP f) (hg : FP g) : FP (fun a => f a * g a) :=
  (hf.toInt.imul hg.toInt).toNat.congr (by intro; rw [← Int.natCast_mul,Int.toNat_natCast])

theorem ndiv (hf : FP f) (hg : FP g) : FP (fun a => f a / g a) :=
  (hf.toInt.idiv hg.toInt).toNat.congr (by intro; rw [← Int.natCast_ediv,Int.toNat_natCast])

theorem nmod (hf : FP f) (hg : FP g) : FP (fun a => f a % g a) :=
  (hf.toInt.imod hg.toInt).toNat.congr (by intro; rw [← Int.natCast_emod,Int.toNat_natCast])

theorem nlt (hf : FP f) (hg : FP g) : FP (fun a => decide (f a < g a)) :=
  (hf.toInt.ilt hg.toInt).congr (by simp)

theorem nle (hf : FP f) (hg : FP g) : FP (fun a => decide (f a ≤ g a)) :=
  le_from_lt (hg.nlt hf)

theorem neq (hf : FP f) (hg : FP g) : FP (fun a => decide (f a = g a)) :=
  eq_from_le (hf.nle hg) (hg.nle hf)

end Natural

theorem magnitude : FP BitWords.magnitude :=
  linear .number (fun w => by
    have h := Nat.size_le.mpr (magnitude_bound w)
    rw [bits_nat,bits_word]
    omega)

theorem natWord : FP BitWords.natWord :=
  linear .digits (fun n => by rw [bits_word,length_natWord,bits_nat]; omega)

theorem intWord : FP BitWords.intWord :=
  FP.id.sign.cons (FP.natWord.comp FP.id.natAbs)

theorem readNat : FP BitWords.readNat := by
  have hs : FP (fun a : Word × Bool × Word => Option.some (BitWords.magnitude a.1)) :=
    (FP.magnitude.comp FP.id.fst).some
  apply (FP.id.uncons.option (.const none) hs).congr
  intro w
  cases w <;> rfl

theorem readInt : FP BitWords.readInt := by
  have hs : FP (fun a : (Word × Bool × Word) × ℕ =>
      Option.some (if a.1.2.1 then -(a.2:ℤ) else (a.2:ℤ))) :=
    (FP.id.fst.snd.fst.signed FP.id.snd).some
  have ht := (FP.readNat.comp FP.id.snd.snd).option (.const none) hs
  apply (FP.id.uncons.option (.const none) ht).congr
  intro w
  cases w with
  | nil => rfl
  | cons b w =>
    simp only [BitModel.uncons,Option.elim_some,BitWords.readInt]
    cases BitWords.readNat w <;> rfl

theorem readRat : FP (fun t : Word × Word => BitWords.readRat t.1 t.2) := by
  have hs : FP (fun t : ((Word × Word) × ℤ) × ℤ =>
      if decide (t.2 = 0) then none else Option.some ((t.1.2:ℚ) / (t.2:ℚ))) :=
    (FP.id.snd.ieq (.const 0)).cond (.const none) (FP.id.fst.snd.incl.qdiv FP.id.snd.incl).some
  have ht := (FP.readInt.comp FP.id.fst.snd).option (.const none) hs
  apply ((FP.readInt.comp FP.id.fst).option (.const none) ht).congr
  rintro ⟨u,v⟩
  unfold BitWords.readRat
  cases hu : BitWords.readInt u <;> cases hv : BitWords.readInt v <;> simp [hv]

end FP

end PlanarHgas.BitModel
