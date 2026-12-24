import PlanarHgas.StackAdd

/-! Binary multiplication and division by a single pass from the high bit
to the low bit. A division step compares the next partial remainder with
the divisor, subtracts it at most once, and emits one quotient bit. -/

namespace PlanarHgas.Stack
open BitWords Polynomial

abbrev natPair (t : ℕ × ℕ) := pair t.1.bits t.2.bits

private def productStep (t : ℕ × ℕ) (b : Bool) (x : ℕ) :=
  Nat.bit false x + if b then t.2 else 0

private theorem product_fold (t : ℕ × ℕ) (s : Word) :
    s.foldr (productStep t) 0 = magnitude s * t.2 := by
  induction s with
  | nil => simp [show magnitude [] = 0 from rfl]
  | cons b s ih =>
    rw [List.foldr_cons,productStep,ih,magnitude_cons]
    cases b <;> simp [Nat.bit,mul_assoc,add_mul]

theorem nmul : Computes (fun t : ℕ × ℕ => pair t.1.bits t.2.bits)
    (fun t => (t.1*t.2).bits) := by
  have h : Computes natPair (fun t => (t.1.bits.foldr (productStep t) 0).bits) := by
    refine Computes.foldr (enc := Nat.bits) (step := productStep) (z := fun _ => 0)
      (Computes.id (u := fun t : ℕ × ℕ => pair t.1.bits t.2.bits)).fst
      (.const []) ?_ X ?_
    · have hs := Computes.id (u := fun t : (ℕ × ℕ) × Bool × ℕ =>
        pair (pair t.1.1.bits t.1.2.bits) (pair [t.2.1] t.2.2.bits))
      have hi : Computes _ (fun t : (ℕ × ℕ) × Bool × ℕ =>
          (if t.2.1 then t.1.2 else 0).bits) :=
        (hs.snd.fst.cond hs.fst.snd (.const [])).congr (fun t => by cases t.2.1 <;> rfl)
      exact ((Computes.const [false]).bit hs.snd.snd).nadd hi
    · intro t s hs
      rw [product_fold,Nat.size_eq_bits_len,eval_X,natPair,length_pair]
      have hl := hs.length_le
      have he : (magnitude s * t.2).size ≤ s.length + t.2.bits.length := by
        rw [Nat.size_le,pow_add,Nat.size_eq_bits_len]
        exact Nat.mul_lt_mul_of_lt_of_lt (magnitude_bound _) (Nat.lt_size_self _)
      omega
  apply h.congr
  intro t
  rw [product_fold,magnitude_bits]

namespace Division

def accept (b : Bool) (r d : ℕ) := !(decide (d = 0) || decide (Nat.bit b r < d))

def advance (t : ℕ × ℕ) (b : Bool) (s : ℕ × ℕ) :=
  let c := accept b s.2 t.2
  let y := Nat.bit b s.2
  (Nat.bit c s.1, if c then y - t.2 else y)

private theorem split (x d : ℕ) (b : Bool) :
    (Nat.bit b x) / d = Nat.bit (accept b (x % d) d) (x / d) ∧
    (Nat.bit b x) % d = if accept b (x % d) d then Nat.bit b (x % d) - d
      else Nat.bit b (x % d) := by
  by_cases hz : d = 0
  · subst d
    simp [accept,Nat.bit]
  have hh := Nat.mod_lt x (Nat.pos_of_ne_zero hz)
  have hu := b.toNat_le
  have hd := Nat.mod_add_div x d
  have he : Nat.bit b x = Nat.bit b (x%d) + 2*(x/d)*d := by
    rw [bit_value,bit_value]
    calc
      _ = 2*(x%d + d*(x/d))+b.toNat := by rw [hd]
      _ = _ := by ring
  have hl : Nat.bit b (x%d) < 2*d := by rw [bit_value]; omega
  by_cases hc : Nat.bit b (x%d) < d
  · have ha : accept b (x%d) d = false := by simp [accept,hz,hc]
    have hq : Nat.bit b x / d = 2*(x/d) := Nat.div_eq_of_lt_le (by omega)
      (by rw [Nat.add_mul,Nat.one_mul]; omega)
    rw [ha]
    refine ⟨by simpa [Nat.bit] using hq,?_⟩
    rw [if_neg (by decide : false ≠ true),Nat.mod_eq_sub_div_mul,hq,he,Nat.add_sub_cancel]
  · have ha : accept b (x%d) d = true := by simp [accept,hz,hc]
    have hq : Nat.bit b x / d = 2*(x/d)+1 :=
      Nat.div_eq_of_lt_le (by rw [Nat.add_mul,Nat.one_mul]; omega)
        (by rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul]; omega)
    rw [ha]
    refine ⟨by simpa [Nat.bit] using hq,?_⟩
    rw [if_pos rfl,Nat.mod_eq_sub_div_mul,hq,Nat.add_mul,Nat.one_mul,he]
    omega

theorem run_eq (t : ℕ × ℕ) (s : Word) :
    s.foldr (advance t) (0,0) = (magnitude s / t.2,magnitude s % t.2) := by
  induction s with
  | nil => simp [show magnitude [] = 0 from rfl]
  | cons b s ih =>
    rw [List.foldr_cons,ih]
    exact Prod.ext (split (magnitude s) t.2 b).1.symm (split (magnitude s) t.2 b).2.symm

theorem computes : Computes natPair (fun t => pair (t.1/t.2).bits (t.1%t.2).bits) := by
  have h : Computes natPair (fun t => natPair (t.1.bits.foldr (advance t) (0,0))) := by
    refine Computes.foldr (enc := natPair) (step := advance) (z := fun _ => (0,0))
      (Computes.id (u := fun t : ℕ × ℕ => pair t.1.bits t.2.bits)).fst
      (.const (pair [] [])) ?_ (C 3*X+1) ?_
    · have hs := Computes.id (u := fun t : (ℕ × ℕ) × Bool × ℕ × ℕ =>
        pair (pair t.1.1.bits t.1.2.bits) (pair [t.2.1] (pair t.2.2.1.bits t.2.2.2.bits)))
      have hd := hs.fst.snd
      have hy := hs.snd.fst.bit hs.snd.snd.snd
      have hc := hd.isZero.binaryBool (hy.nlt hd) (fun x y => !(x || y))
      apply ((hc.bit hs.snd.snd.fst).pair (hc.cond (hy.nsub hd) hy)).congr
      intro t
      simp only [advance,natPair,accept,apply_ite Nat.bits]
      rfl
    · intro t s hs
      rw [run_eq,natPair,length_pair,eval_add,eval_mul,eval_C,eval_X,eval_one,
        Nat.size_eq_bits_len,Nat.size_eq_bits_len,natPair,length_pair]
      have hu := (Nat.size_le.mpr (magnitude_bound s)).trans hs.length_le
      have hq := (Nat.size_le_size (Nat.div_le_self (magnitude s) t.2)).trans hu
      have hr := (Nat.size_le_size (Nat.mod_le (magnitude s) t.2)).trans hu
      dsimp only
      omega
  apply h.congr
  intro t
  rw [run_eq,magnitude_bits]

end Division

theorem ndiv : Computes (fun t : ℕ × ℕ => pair t.1.bits t.2.bits)
    (fun t => (t.1/t.2).bits) := Division.computes.fst

theorem nmod : Computes (fun t : ℕ × ℕ => pair t.1.bits t.2.bits)
    (fun t => (t.1%t.2).bits) := Division.computes.snd

namespace Computes
variable {A : Type} {u : A → Word} {f g : A → ℕ}

theorem nmul (hf : Computes u (fun a => (f a).bits)) (hg : Computes u (fun a => (g a).bits)) :
    Computes u (fun a => (f a * g a).bits) :=
  (hf.pair hg).trans (Stack.nmul.reindex (fun a => (f a,g a)))

theorem ndiv (hf : Computes u (fun a => (f a).bits)) (hg : Computes u (fun a => (g a).bits)) :
    Computes u (fun a => (f a / g a).bits) :=
  (hf.pair hg).trans (Stack.ndiv.reindex (fun a => (f a,g a)))

theorem nmod (hf : Computes u (fun a => (f a).bits)) (hg : Computes u (fun a => (g a).bits)) :
    Computes u (fun a => (f a % g a).bits) :=
  (hf.pair hg).trans (Stack.nmod.reindex (fun a => (f a,g a)))

end Computes
end PlanarHgas.Stack
