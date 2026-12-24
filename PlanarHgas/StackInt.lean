import PlanarHgas.StackNat

/-!
# Signed arithmetic on stacks

The sign bit of zero is always false. For Euclidean division a negative
dividend with a nonzero remainder increases the absolute quotient by
one. The divisor-zero branch returns zero.
-/
namespace PlanarHgas.Stack
open BitWords

def signed (b : Bool) (n : ℕ) : ℤ := if b then -(n:ℤ) else (n:ℤ)

theorem signed_spec (z : ℤ) : signed (decide (z < 0)) z.natAbs = z := by
  simp only [signed,decide_eq_true_eq]
  split <;> omega

theorem sign : Computes int (fun z => [decide (z < 0)]) :=
  (Computes.id (u := int)).head

theorem natAbs : Computes int (fun z => z.natAbs.bits) :=
  (Computes.id (u := int)).tail

namespace Computes
variable {A : Type} {u : A → Word} {b : A → Bool} {n : A → ℕ} {f : A → ℤ}

theorem sign (h : Computes u (fun x => int (f x))) :
    Computes u (fun x => [decide (f x < 0)]) :=
  h.trans (Stack.sign.reindex f)

theorem natAbs (h : Computes u (fun x => int (f x))) :
    Computes u (fun x => (f x).natAbs.bits) :=
  h.trans (Stack.natAbs.reindex f)

theorem signed (hb : Computes u (fun x => [b x])) (hn : Computes u (fun x => (n x).bits)) :
    Computes u (fun x => int (Stack.signed (b x) (n x))) := by
  apply ((hb.binaryBool hn.isZero (fun s z => s && !z)).cons hn).congr
  intro x
  cases b x with
  | false => simp [Stack.signed,int]
  | true =>
    by_cases h : n x = 0
    · simp [Stack.signed,int,h]
    · simp [Stack.signed,int,h,Nat.pos_of_ne_zero h]

theorem ofNat (hn : Computes u (fun x => (n x).bits)) :
    Computes u (fun x => int (n x)) :=
  (Computes.const [false]).signed hn

theorem ineg (hf : Computes u (fun x => int (f x))) :
    Computes u (fun x => int (-f x)) := by
  apply ((hf.sign.unaryBool (!·)).signed hf.natAbs).congr
  intro x
  congr 1
  simp only [Stack.signed,Bool.not_eq_true',decide_eq_false_iff_not]
  split <;> omega

end Computes

theorem intOf : Computes (fun t : Bool × ℕ => pair [t.1] t.2.bits)
    (fun t => int (if t.1 then -(t.2:ℤ) else (t.2:ℤ))) :=
  Computes.id.fst.signed Computes.id.snd

theorem ineg : Computes int (fun z => int (-z)) := Computes.id.ineg

def intPair (t : ℤ × ℤ) := pair (int t.1) (int t.2)

private theorem firstInt : Computes intPair (fun t => int t.1) :=
  (Computes.id (u := fun t : ℤ × ℤ => pair (int t.1) (int t.2))).fst

private theorem secondInt : Computes intPair (fun t => int t.2) :=
  (Computes.id (u := fun t : ℤ × ℤ => pair (int t.1) (int t.2))).snd

private theorem signed_add (a b : Bool) (m n : ℕ) :
    (if xor a b then
      if decide (m < n) then int (signed b (n-m)) else int (signed a (m-n))
     else int (signed a (m+n))) = int (signed a m + signed b n) := by
  cases a <;> cases b <;> simp [signed,add_comm] <;> split <;> congr 1 <;> omega

theorem iadd : Computes (fun t : ℤ × ℤ => pair (int t.1) (int t.2))
    (fun t => int (t.1+t.2)) := by
  have hm := firstInt.natAbs
  have hn := secondInt.natAbs
  have ha := firstInt.sign
  have hb := secondInt.sign
  have hu := (hm.nlt hn).cond (hb.signed (hn.nsub hm)) (ha.signed (hm.nsub hn))
  apply ((ha.binaryBool hb xor).cond hu (ha.signed (hm.nadd hn))).congr
  intro t
  rw [signed_add,signed_spec,signed_spec]

theorem isub : Computes (fun t : ℤ × ℤ => pair (int t.1) (int t.2))
    (fun t => int (t.1-t.2)) := by
  apply ((firstInt.pair secondInt.ineg).trans
    (iadd.reindex (fun t : ℤ × ℤ => (t.1,-t.2)))).congr
  intro t
  rw [sub_eq_add_neg]

theorem ilt : Computes (fun t : ℤ × ℤ => pair (int t.1) (int t.2))
    (fun t => [decide (t.1 < t.2)]) := by
  apply isub.sign.congr
  intro t
  simp

private theorem signed_mul (a b : Bool) (m n : ℕ) :
    signed (xor a b) (m*n) = signed a m * signed b n := by
  cases a <;> cases b <;> simp [signed]

theorem imul : Computes (fun t : ℤ × ℤ => pair (int t.1) (int t.2))
    (fun t => int (t.1*t.2)) := by
  apply ((firstInt.sign.binaryBool secondInt.sign xor).signed
    (firstInt.natAbs.nmul secondInt.natAbs)).congr
  intro t
  rw [signed_mul,signed_spec,signed_spec]

private def increment (a : Bool) (m n : ℕ) :=
  a && !(decide (n = 0) || decide (m%n = 0))

private theorem signed_div (a b : Bool) (m n : ℕ) :
    signed (xor a b) (if increment a m n then m/n+1 else m/n) = signed a m / signed b n := by
  by_cases hn : n = 0
  · cases a <;> cases b <;> simp [signed,increment,hn]
  by_cases h : n ∣ m
  · have he : (n:ℤ) ∣ (m:ℤ) := Int.ofNat_dvd.mpr h
    cases a <;> cases b <;>
      simp [signed,increment,Nat.mod_eq_zero_of_dvd h,Int.natCast_ediv,
        Int.ediv_neg,Int.neg_ediv_of_dvd he]
  · have he : ¬ (n:ℤ) ∣ (m:ℤ) := mt Int.ofNat_dvd.mp h
    have hm : m%n ≠ 0 := mt Nat.dvd_of_mod_eq_zero h
    cases a <;> cases b <;>
      simp [signed,increment,hn,hm,Int.natCast_ediv,Int.ediv_neg,Int.neg_ediv,he,
        Int.sign_natCast_of_ne_zero hn] <;> omega

theorem idiv : Computes (fun t : ℤ × ℤ => pair (int t.1) (int t.2))
    (fun t => int (t.1/t.2)) := by
  have hm := firstInt.natAbs
  have hn := secondInt.natAbs
  have hq := hm.ndiv hn
  have hr := hn.isZero.binaryBool (hm.nmod hn).isZero (fun a b => !(a || b))
  have hi := firstInt.sign.binaryBool hr (· && ·)
  have hu : Computes intPair (fun t => (if increment (decide (t.1 < 0)) t.1.natAbs t.2.natAbs
      then t.1.natAbs/t.2.natAbs+1 else t.1.natAbs/t.2.natAbs).bits) := by
    apply (hi.cond (hq.nadd (g := fun _ => 1) (.const (Nat.bits 1))) hq).congr
    intro t
    simp only [increment,apply_ite Nat.bits]
    rfl
  apply ((firstInt.sign.binaryBool secondInt.sign xor).signed hu).congr
  intro t
  rw [signed_div,signed_spec,signed_spec]

namespace Computes
variable {A : Type} {u : A → Word} {f g : A → ℤ}

theorem iadd (hf : Computes u (fun a => int (f a))) (hg : Computes u (fun a => int (g a))) :
    Computes u (fun a => int (f a + g a)) :=
  (hf.pair hg).trans (Stack.iadd.reindex (fun a => (f a,g a)))

theorem isub (hf : Computes u (fun a => int (f a))) (hg : Computes u (fun a => int (g a))) :
    Computes u (fun a => int (f a - g a)) :=
  (hf.pair hg).trans (Stack.isub.reindex (fun a => (f a,g a)))

theorem imul (hf : Computes u (fun a => int (f a))) (hg : Computes u (fun a => int (g a))) :
    Computes u (fun a => int (f a * g a)) :=
  (hf.pair hg).trans (Stack.imul.reindex (fun a => (f a,g a)))

theorem idiv (hf : Computes u (fun a => int (f a))) (hg : Computes u (fun a => int (g a))) :
    Computes u (fun a => int (f a / g a)) :=
  (hf.pair hg).trans (Stack.idiv.reindex (fun a => (f a,g a)))

theorem ilt (hf : Computes u (fun a => int (f a))) (hg : Computes u (fun a => int (g a))) :
    Computes u (fun a => [decide (f a < g a)]) :=
  (hf.pair hg).trans (Stack.ilt.reindex (fun a => (f a,g a)))

end Computes
end PlanarHgas.Stack
