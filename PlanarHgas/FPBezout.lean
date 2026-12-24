import PlanarHgas.FPAlgLcm
import PlanarHgas.QuasiSlots

/-! The Bézout coefficient used to locate the first weighted monomial.
The number of Euclidean divisions is bounded by twice the binary size
of the first weight. -/
namespace PlanarHgas.BitModel
namespace Bezout
open Polynomial
open private second_remainder from PlanarHgas.HermiteBitModel

abbrev State := (ℕ × ℕ) × ℤ × ℤ

def step (w : State) : State :=
  let x := w.1.1
  let y := w.1.2
  if x = 0 then w else ((y%x,x),w.2.2 - ((y/x:ℕ):ℤ)*w.2.1,w.2.1)

theorem step_fp : FP step := by
  have hx : FP (fun w : State => w.1.1) := FP.id.fst.fst
  have hy : FP (fun w : State => w.1.2) := FP.id.fst.snd
  have a := FP.id.snd.snd.isub ((hy.ndiv hx).toInt.imul FP.id.snd.fst)
  apply ((hx.neq (.const 0)).cond FP.id
    (((hy.nmod hx).pair hx).pair (a.pair FP.id.snd.fst))).congr
  simp [step]

theorem value (b x y : ℕ) (a a' t t' : ℤ) (hx : x.size ≤ b) :
    (step^[2*b] ((x,y),a,a')).2.2 = (Nat.xgcdAux x a t y a' t').2.1 := by
  induction b generalizing x y a a' t t' with
  | zero =>
    have hx' : x = 0 := by simpa using Nat.size_le.mp hx
    subst x
    rfl
  | succ b ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply]
    by_cases hz : x = 0
    · subst x
      rw [Function.iterate_fixed (show step ((0,y),a,a') = ((0,y),a,a') from rfl)]
      exact ih 0 y a a' t t' (by simp)
    rw [Nat.xgcdAux_rec (Nat.pos_of_ne_zero hz)]
    by_cases hy : y%x = 0
    · simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,step,hz,if_false,hy,
        if_true,Nat.xgcd_zero_left]
      exact congrArg (fun s : State => s.2.2) (Function.iterate_fixed (by rfl) (2*b))
    rw [Nat.xgcdAux_rec (Nat.pos_of_ne_zero hy)]
    have h := Nat.size_le.mp hx
    rw [pow_succ] at h
    have h' := second_remainder x y (by omega) (by omega)
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,step,hz,hy,if_false]
    exact ih _ _ _ _ _ _ (Nat.size_le.mpr (by omega))


def Bound (n m : ℕ) (s : State) :=
  s.1.1.size ≤ n ∧ s.1.2.size ≤ n ∧ s.2.1.natAbs.size ≤ m ∧ s.2.2.natAbs.size ≤ m

theorem step_bound {s : State} {n m : ℕ} (hs : Bound n m s) :
    Bound n (m+(n+1)) (step s) := by
  obtain ⟨⟨x,y⟩,a,b⟩ := s
  obtain ⟨hx,hy,ha,hb⟩ := hs
  dsimp only at hx hy ha hb
  unfold step
  dsimp only
  split
  · unfold Bound; dsimp only; omega
  refine ⟨(Nat.size_le_size (Nat.mod_le _ _)).trans hy,hx,?_,ha.trans (Nat.le_add_right ..)⟩
  dsimp only
  have hq := Nat.size_le.mp ((Nat.size_le_size (Nat.div_le_self y x)).trans hy)
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq (Nat.size_le.mp ha)
  have hb' := Nat.size_le.mp hb
  have h := Int.natAbs_sub_le b (((y / x : ℕ) : ℤ)*a)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at h
  rw [← Nat.add_assoc,Nat.size_le,pow_succ,mul_two]
  rw [← pow_add,Nat.add_comm n] at hm
  have he : (2:ℕ)^m ≤ 2^(m+n) := Nat.pow_le_pow_right (by decide) (by omega)
  omega


theorem run_bound (t : ℕ × ℕ) (k : ℕ) :
    Bound (bits t) (1+k*(bits t+1)) (step^[k] (t,1,0)) := by
  induction k with
  | zero =>
    obtain ⟨x,y⟩ := t
    simp only [Bound,Function.iterate_zero_apply,bits_pair,bits_nat,Nat.zero_mul,Nat.add_zero]
    exact ⟨by omega,by omega,by decide,by decide⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
    exact step_bound ih

theorem run_fp : FP (fun t : ℕ × ℕ => step^[2*t.1.size] (t,1,0)) := by
  have h : FP (fun t : ℕ × ℕ => 2*t.1.size) := (FP.const 2).nmul FP.id.fst.nsize
  apply FP.iterate h (FP.id.pair (.const (1,0))) (step_fp.comp FP.id.snd)
    (C 2*X) (C 2*X+C 2*(1+C 2*X*(X+1))+C 6)
  · rintro ⟨x,y⟩
    simp only [eval_mul,eval_C,eval_X,bits_pair,bits_nat]
    omega
  intro t k hk
  have ht : t.1.size ≤ bits t := (Nat.le_add_right _ 1).trans (Nat.le_add_right ..)
  have hh := Nat.mul_le_mul_right (bits t+1) (hk.trans (Nat.mul_le_mul_left 2 ht))
  have hs := run_bound t k
  change bits (step^[k] (t,1,0)) ≤ _
  generalize step^[k] (t,1,0) = s at *
  obtain ⟨⟨x,y⟩,a,b⟩ := s
  simp only [Bound] at hs
  simp only [bits_pair,bits_nat,bits_int,eval_add,eval_mul,eval_X,eval_C,eval_one]
  omega

end Bezout

open Quasi.Input

theorem gcdA_fp : FP (fun t : ℕ × ℕ => Nat.gcdA t.1 t.2) := by
  apply Bezout.run_fp.snd.snd.congr
  rintro ⟨x,y⟩
  exact Bezout.value x.size x y 1 0 0 1 le_rfl

abbrev Header := ℕ × ℕ × ℕ

theorem offset_fp : FP (fun t : Header => offset t.1 t.2.1 t.2.2) :=
  (FP.id.snd.snd.toInt.imul (gcdA_fp.comp (FP.id.fst.pair FP.id.snd.fst))).imod
    FP.id.snd.fst.toInt |>.toNat

theorem residualDegree_fp : FP (fun t : Header => residualDegree t.1 t.2.1 t.2.2) := by
  have u := FP.id.fst.nmul offset_fp
  have v : FP (fun t : Header => t.2.1 * offset t.2.1 t.1 t.2.2) :=
    FP.id.snd.fst.nmul (offset_fp.comp (FP.id.snd.fst.pair (FP.id.fst.pair FP.id.snd.snd)))
  exact (FP.id.snd.snd.toInt.isub (u.nadd v).toInt).idiv (FP.id.fst.nmul FP.id.snd.fst).toInt

theorem slots_fp : FP (fun t : Header => slots t.1 t.2.1 t.2.2) :=
  (residualDegree_fp.iadd (.const 1)).toNat

end PlanarHgas.BitModel
