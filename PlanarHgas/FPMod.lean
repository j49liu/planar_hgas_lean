import PlanarHgas.FPReadProgram
import PlanarHgas.CHTable

/-! Cost of querying one integer straight-line program modulo a positive
binary integer, with a width bound for every register table. -/
namespace PlanarHgas.BitModel
open Slp BitWords Compiler Polynomial

theorem FP.reduceLeft {A B D : Type} [Width A] [Width B] [Width D]
    {v : A → List B} {z : A → D} {f : A × D × B → D}
    (hv : FP v) (hz : FP z) (hf : FP f) (p : ℕ[X])
    (hp : ∀ a (l : List B), l.length ≤ (v a).length →
      bits (l.foldl (fun d b => f (a,d,b)) (z a)) ≤ p.eval (bits a)) :
    FP (fun a => (v a).foldl (fun d b => f (a,d,b)) (z a)) := by
  let g := fun t : A × B × D => f (t.1,t.2.2,t.2.1)
  have hg : FP g := hf.comp (FP.id.fst.pair (FP.id.snd.snd.pair FP.id.snd.fst))
  have he (a : A) (l : List B) :
      fold g a (z a) l = l.reverse.foldl (fun d b => f (a,d,b)) (z a) := by
    unfold fold
    induction l <;> simp_all [g]
  apply (hv.reverse.reduce hz hg p ?_).congr
  · intro a
    rw [he,List.reverse_reverse]
  · intro a l hl
    rw [he]
    exact hp a l.reverse (by simpa using hl.length_le)


namespace ModEval

def applyOp (a : Bool × Bool) (x y : ℤ) :=
  if a.1 then x*y else if a.2 then x-y else x+y

def append (m : ℕ) (xs : List ℤ) (g : RatGate) :=
  xs ++ [applyOp g.1 (xs[g.2.1]?.getD 0) (xs[g.2.2]?.getD 0) % (m:ℤ)]

def run (m : ℕ) (l : List RatGate) := l.foldl (append m) [1 % (m:ℤ)]

theorem append_fp : FP (fun t : ℕ × List ℤ × RatGate => append t.1 t.2.1 t.2.2) := by
  have x : FP (fun t : ℕ × List ℤ × RatGate => t.2.1[t.2.2.2.1]?.getD 0) :=
    (FP.id.snd.fst.getElem? FP.id.snd.snd.snd.fst).getD (.const 0)
  have y : FP (fun t : ℕ × List ℤ × RatGate => t.2.1[t.2.2.2.2]?.getD 0) :=
    (FP.id.snd.fst.getElem? FP.id.snd.snd.snd.snd).getD (.const 0)
  have z := FP.id.snd.snd.fst.fst.cond (x.imul y)
    (FP.id.snd.snd.fst.snd.cond (x.isub y) (x.iadd y))
  exact FP.id.snd.fst.snoc (z.imod FP.id.fst.toInt)

theorem mod_bits {m : ℕ} (hm : 0 < m) (z : ℤ) : bits (z % (m:ℤ)) ≤ bits m + 1 := by
  rw [bits_int,bits_nat]
  have h := Int.emod_lt_of_pos z (show (0:ℤ) < m by omega)
  have hn := Int.emod_nonneg z (show (m:ℤ) ≠ 0 by omega)
  exact Nat.add_le_add_right (Nat.size_le_size (by omega)) _



theorem run_bits {m : ℕ} (hm : 0 < m) (l : List RatGate) :
    bits (run m l) ≤ (l.length+1)*(bits m+2) := by
  induction l using List.reverseRecOn with
  | nil =>
    change bits [1%(m:ℤ)] ≤ 1*(bits m+2)
    rw [bits_cons,bits_nil,one_mul]
    have := mod_bits hm 1
    omega
  | append_singleton l g ih =>
    rw [run,List.foldl_append,← run,List.foldl_cons,List.foldl_nil,append,bits_append,
      bits_cons,bits_nil,List.length_append,List.length_singleton,Nat.succ_mul]
    have := mod_bits hm (applyOp g.1 ((run m l)[g.2.1]?.getD 0) ((run m l)[g.2.2]?.getD 0))
    omega

theorem run_fp : FP (fun t : ℕ × List RatGate => run (max t.1 1) t.2) := by
  have hm : FP (fun t : ℕ × List RatGate => max t.1 1) := FP.id.fst.nmax (.const 1)
  have h := append_fp.comp ((hm.comp FP.id.fst).pair FP.id.snd)
  apply FP.reduceLeft FP.id.snd (((FP.const 1).imod hm.toInt).cons (.const []))
    h ((X+1)*(X+C 4))
  rintro ⟨m,vs⟩ l hl
  change bits (run (max m 1) l) ≤ _
  apply (run_bits (by omega) _).trans
  simp only [eval_mul,eval_add,eval_X,eval_one,eval_C,bits_pair,bits_nat]
  have hlen := length_le vs
  change l.length ≤ vs.length at hl
  apply Nat.mul_le_mul
  · omega
  · rcases le_total m 1 with hm'|hm' <;>
      simp only [max_eq_left, max_eq_right,hm',Nat.size_one] <;> omega

theorem run_eq (m : ℕ) {n : ℕ} (p : Program n) :
    run m (raw p) = (CHR.residues m p).toList := by
  induction p with
  | one => rfl
  | @step n p op i j ih =>
    have hi : (CHR.residues m p).toList[i.val]?.getD 0 = (CHR.residues m p)[i.val] := by
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp
    have hj : (CHR.residues m p).toList[j.val]?.getD 0 = (CHR.residues m p)[j.val] := by
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp
    rw [raw_step,run,List.foldl_append,← run,ih,List.foldl_cons,List.foldl_nil,
      append,CHR.residues,Vector.toList_push]
    dsimp only
    rw [hi,hj]
    cases op <;> rfl

def result (x : ℕ × List RatGate) :=
  (run (max x.1 1) x.2)[x.2.length]?.getD 0

theorem result_fp : FP result := (run_fp.getElem? FP.id.snd.length).getD (.const 0)

theorem result_eq {m n : ℕ} (hm : 0 < m) (p : Program n) :
    result (m,raw p) = CHR.residue m p := by
  simp only [result,max_eq_left (show 1 ≤ m from hm),raw_length,run_eq,CHR.residue]
  rw [List.getElem?_eq_getElem (by simp)]
  simp

end ModEval
end PlanarHgas.BitModel
