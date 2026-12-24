import PlanarHgas.FPDenseEval
import PlanarHgas.FPIterate

/-! A bounded shift and an exact iterative presentation of both versions
of dense polynomial long division. The state records the current dividend
and the partial quotient. Once a stop condition holds it stays fixed. -/
namespace PlanarHgas.BitModel

open DenseRat Polynomial

/-- A binary shift count must be bounded in value because the output
materializes each padding coefficient. -/
theorem FP.shift {A : Type} [Width A] [HasFuel A] {n : A → ℕ} {a : A → Coefs}
    (hn : FP n) (ha : FP a) (p : ℕ[X]) (hp : ∀ x, n x ≤ p.eval (bits x)) :
    FP (fun x => DenseRat.shift (n x) (a x)) :=
  (hn.replicate (.const 0) p hp).append ha

namespace DenseDivision

open private cancel remAux cancel_degree from PlanarHgas.DenseRat
open private term term_degree quotAux from PlanarHgas.DenseDiv

abbrev State := Coefs × Coefs

variable {a b u : Coefs} {mode : Bool} {n : ℕ}

def advance (mode : Bool) (b : Coefs) (s : State) : State :=
  let a := s.1
  if lc a = 0 then s
  else if lc b = 0 then s
  else if deg a < deg b then s
  else
    let q := term a b
    (if mode then sub a (mul q b) else cancel a b,add s.2 q)

theorem advance_fp (mode : Bool) :
    FP (fun t : (Coefs × Coefs) × State => advance mode t.1.2 t.2) := by
  let T := (Coefs × Coefs) × State
  let a : T → Coefs := fun t => t.2.1
  let b : T → Coefs := fun t => t.1.2
  have ha : FP a := FP.id.snd.fst
  have hb : FP b := FP.id.fst.snd
  have hn := (deg_fp.comp ha).nsub (deg_fp.comp hb)
  have hbound (x : T) : deg (a x)-deg (b x) ≤ X.eval (bits x) := by
    obtain ⟨p,u,v⟩ := x
    have hi := (deg_le_length u).trans (length_le u)
    change deg u - deg p.2 ≤ X.eval (bits p + (bits u + bits v))
    rw [eval_X]
    omega
  have hr := (lc_fp.comp ha).qdiv (lc_fp.comp hb)
  have ht : FP (fun x => term (a x) (b x)) :=
    hn.shift (hr.cons (.const [])) X hbound
  have hc : FP (fun x => cancel (a x) (b x)) :=
    sub_fp.comp (ha.pair (hn.shift (scale_fp.comp (hr.pair hb)) X hbound))
  have hq := sub_fp.comp (ha.pair (mul_fp.comp (ht.pair hb)))
  have hstep := ((FP.const mode).cond hq hc).pair (add_fp.comp (FP.id.snd.snd.pair ht))
  have h₁ := ((deg_fp.comp ha).nlt (deg_fp.comp hb)).cond FP.id.snd hstep
  have h₂ := ((lc_fp.comp hb).qeq (.const 0)).cond FP.id.snd h₁
  apply (((lc_fp.comp ha).qeq (.const 0)).cond FP.id.snd h₂).congr
  simp [a,b,advance]

private theorem add_empty (a : Coefs) : add a [] = a := by cases a <;> rfl

private theorem assoc (a b c : Coefs) : add (add a b) c = add a (add b c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons x a ih =>
    cases b with
    | nil => rfl
    | cons y b =>
      cases c with
      | nil => simp [add_empty]
      | cons z c => simp only [add,ih,add_assoc]

def finish (s : State) : Coefs := if lc s.1 = 0 then [] else s.1

theorem finish_fp : FP finish := by
  apply (((lc_fp.comp FP.id.fst).qeq (.const 0)).cond (.const []) FP.id.fst).congr
  simp [finish]

theorem stopped {s : State}
    (h : lc s.1 = 0 ∨ lc b = 0 ∨ deg s.1 < deg b) (mode : Bool) (n : ℕ) :
    (advance mode b)^[n] s = s := by
  apply Function.iterate_fixed
  rcases h with h|h|h <;> simp [advance,h]

theorem rem_eq (n : ℕ) (a b u : Coefs) (hn : poly a ≠ 0 → (poly a).natDegree < n) :
    finish ((advance false b)^[n] (a,u)) = remAux b n a := by
  induction n generalizing a u with
  | zero =>
    have h : lc a = 0 := (lc_eq_zero_iff a).mpr (by
      by_contra he
      exact Nat.not_lt_zero _ (hn he))
    simp [finish,h,remAux]
  | succ n ih =>
    rw [remAux]
    by_cases ha : lc a = 0
    · rw [stopped (s := (a,u)) (b := b) (Or.inl ha)]
      simp [finish,ha]
    rw [if_neg ha]
    by_cases hb : lc b = 0 ∨ deg a < deg b
    · rw [stopped (s := (a,u)) (b := b) (Or.inr hb),if_pos hb]
      simp [finish,ha]
    rw [if_neg hb,Function.iterate_succ_apply]
    obtain ⟨hb,hd⟩ := not_or.mp hb
    simp only [advance,ha,hb,hd,if_false,Bool.false_eq_true]
    apply ih
    intro hc
    have h' := (lc_ne_zero_iff a).mp ha
    have ht := cancel_degree a b h' ((lc_ne_zero_iff b).mp hb) (le_of_not_gt hd)
    exact (natDegree_lt_natDegree hc ht).trans_le (Nat.le_of_lt_succ (hn h'))

theorem quot_eq (n : ℕ) (a b u : Coefs) (hb : lc b ≠ 0) :
    ((advance true b)^[n] (a,u)).2 = add u (quotAux b n a) := by
  induction n generalizing a u with
  | zero => simp [quotAux,add_empty]
  | succ n ih =>
    rw [quotAux]
    by_cases ha : lc a = 0
    · rw [stopped (s := (a,u)) (b := b) (Or.inl ha),if_pos (Or.inl ha),add_empty]
    by_cases hd : deg a < deg b
    · rw [stopped (s := (a,u)) (b := b) (Or.inr (Or.inr hd)),if_pos (Or.inr hd),add_empty]
    rw [if_neg (not_or.mpr ⟨ha,hd⟩),Function.iterate_succ_apply]
    simp only [advance,ha,hb,hd,if_false,if_true]
    rw [ih,assoc]

open LongDivision

theorem advance_row {j : ℕ} {s : State} (hr : Rows a b j s.1) (mode : Bool) :
    ∃ i, Rows a b i (advance mode b s).1 := by
  by_cases ha : lc s.1 = 0
  · exact ⟨j,by simpa [advance,ha] using hr⟩
  by_cases hb : lc b = 0
  · exact ⟨j,by simpa [advance,hb] using hr⟩
  by_cases hd : deg s.1 < deg b
  · exact ⟨j,by simpa [advance,hd] using hr⟩
  have hp := (lc_ne_zero_iff _).mp ha
  have hq := (lc_ne_zero_iff _).mp hb
  refine ⟨j+1,hr.next ha ?_ ?_⟩
  · cases mode
    · exact Or.inl (by simp only [advance,ha,hb,hd,if_false,Bool.false_eq_true]; rfl)
    · exact Or.inr (by simp only [advance,ha,hb,hd,if_false,if_true]; rfl)
  · cases mode
    · simpa [advance,ha,hb,hd] using cancel_degree _ _ hp hq (le_of_not_gt hd)
    · simpa [advance,ha,hb,hd] using term_degree _ _ hp hq (le_of_not_gt hd)

end DenseDivision
end PlanarHgas.BitModel
