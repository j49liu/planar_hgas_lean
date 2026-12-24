import PlanarHgas.FPCompilerState

/-! The threshold by repeated squaring, followed by a signed comparison. -/
namespace PlanarHgas.BitModel
namespace Compiler
open Slp Polynomial

variable {n : ℕ}

def squareList (t : List RatGate × List Unit) :=
  t.1 ++ (List.range t.2.length).map (fun i => (tag .mul,t.1.length+i,t.1.length+i))

theorem squareList_fp : FP squareList := by
  have h : FP (fun t : List RatGate × List Unit => List.range t.2.length) :=
    FP.id.snd.length.range X (fun t => by
      rw [eval_X]; exact (length_le _).trans (Nat.le_add_left ..))
  exact FP.id.fst.append (h.mapWith ((FP.const (tag .mul)).pair
    ((FP.id.fst.fst.length.nadd FP.id.snd).pair (FP.id.fst.fst.length.nadd FP.id.snd))))

theorem squareList_eq (p : Program n) (q : ℕ) :
    raw (p.squares q) = squareList (raw p,List.replicate q ()) := by
  induction q with
  | zero => simp [Program.squares,squareList]
  | succ q ih =>
    rw [Program.squares,raw_step,ih]
    simp [squareList,List.range_succ]

def orient (t : List RatGate × ℤ) : List RatGate :=
  let k := t.1.length
  let z := t.1 ++ [(tag .sub,0,0)]
  if t.2 = 1 then z ++ [(tag .sub,k,k+1)] else z ++ [(tag .sub,k+1,k)]

theorem orient_eq (p : Program n) (σ : ℤ) :
    raw (p.orient σ) = orient (raw p,σ) := by
  unfold Program.orient orient
  dsimp only
  split <;> simp


theorem orient_fp : FP orient := by
  have hz : FP (fun t : List RatGate × ℤ => t.1 ++ [(tag .sub,0,0)]) :=
    FP.id.fst.append (.const _)
  have k : FP (fun t : List RatGate × ℤ => t.1.length) := FP.id.fst.length
  have hs := k.nadd (.const 1)
  apply ((FP.id.snd.ieq (.const 1)).cond
    (hz.snoc ((FP.const (tag .sub)).pair (k.pair hs)))
    (hz.snoc ((FP.const (tag .sub)).pair (hs.pair k)))).congr
  simp [orient]

def threshold (t : List RatGate × List Unit × ℤ) : List RatGate :=
  let a := squareList (t.1 ++ [(tag .add,0,0)],t.2.1)
  orient (a ++ [(tag .add,a.length,a.length)],t.2.2)

theorem threshold_fp : FP threshold := by
  have a : FP (fun t : List RatGate × List Unit × ℤ =>
      squareList (t.1 ++ [(tag .add,0,0)],t.2.1)) :=
    squareList_fp.comp ((FP.id.fst.append (.const _)).pair FP.id.snd.fst)
  exact orient_fp.comp ((a.snoc ((FP.const (tag .add)).pair
    (a.length.pair a.length))).pair FP.id.snd.snd)

theorem threshold_eq (p : Program n) (q : ℕ) (σ : ℤ) :
    raw (p.threshold q σ) = threshold (raw p,List.replicate q (),σ) := by
  rw [Program.threshold,orient_eq,raw_step,threshold]
  have h := squareList_eq (p.step .add 0 0) q
  simp only [raw_step,Fin.val_zero] at h
  simp only [← h,raw_length,Fin.val_last]


def finish (t : List RatGate × Addr) : List RatGate :=
  let n := t.1.length
  t.1 ++ [(tag .mul,n,t.2.1),(tag .sub,n+1,t.2.2),(tag .mul,n+2,t.2.2)]

theorem finish_fp : FP finish := by
  have k : FP (fun t : List RatGate × Addr => t.1.length) := FP.id.fst.length
  have h₁ := (FP.const (tag .mul)).pair (k.pair FP.id.snd.fst)
  have h₂ := (FP.const (tag .sub)).pair ((k.nadd (.const 1)).pair FP.id.snd.snd)
  have h₃ := (FP.const (tag .mul)).pair ((k.nadd (.const 2)).pair FP.id.snd.snd)
  exact FP.id.fst.append (h₁.cons (h₂.cons (h₃.cons (.const []))))

theorem query_eq (p : Program n) (i j : Fin (n+1)) (q : ℕ) (σ : ℤ) :
    raw (p.query i j q σ) =
      finish (threshold (raw p,List.replicate q (),σ),i.val,j.val) := by
  rw [← threshold_eq,Program.query,raw_step,raw_step,raw_step,finish]
  simp [Program.acrossThreshold,Program.keep]

end Compiler
end PlanarHgas.BitModel
