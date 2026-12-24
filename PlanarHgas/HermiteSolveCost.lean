import PlanarHgas.HermiteOperatorCost

/-!
# Binary charges for the elimination with its original operator

The accumulated projection is a closure over stored pivot columns.
Applying that closure calls the original operator once, followed by
one cancellation for each earlier pivot. The recursive solve and each
operator evaluation are shared between the value and charge components.
-/

namespace PlanarHgas.DenseRat.Binary
open Elimination Subdivision

variable {n N m B C : ℕ} {a y w : List ℚ} {f P : List ℚ → List ℚ}
  {g : List ℚ → List ℚ × ℕ}

def cancelRun (w : List ℚ) (v : List ℚ × ℕ) : List ℚ × ℕ :=
  let r := factor w v.1
  let u := scale r w
  (sub v.1 u,v.2 + 4*visit w v.1 + visit v.1 u)

def solveRun : ℕ → (List ℚ → List ℚ × ℕ) → List ℚ → List ℚ × ℕ
  | 0,_,_ => ([],0)
  | n+1,g,a =>
    let e := basis n
    let w := g e
    let t := cancelRun w.1 (a,0)
    let u := solveRun n (fun y => cancelRun w.1 (g y)) t.1
    let v := g u.1
    let r := factor w.1 a - factor w.1 v.1
    (add u.1 (scale r e),w.2 + t.2 + u.2 + v.2 + 4*visit w.1 a +
      4*visit w.1 v.1 + visit e e + visit u.1 (scale r e))

theorem solveRun_eq (n : ℕ) (g : List ℚ → List ℚ × ℕ) (a : List ℚ) :
    (solveRun n g a).1 = linearSolve n (fun y => (g y).1) a := by
  induction n generalizing g a with
  | zero => rfl
  | succ n ih => simp only [solveRun,solve_succ,ih,cancelRun,Elimination.cancel]

private theorem cancelRun_cost {v : List ℚ × ℕ} (h : CancelBound B w v.1)
    (hw : w.length ≤ B) (hv : v.1.length ≤ B) :
    (cancelRun w v).2 ≤ v.2 + 5*visitBound B := by
  have hc : Box B (scale (factor w v.1) w) :=
    ⟨by simpa [scale] using hw,h.2.2.2.2.1⟩
  have hv' : Box B v.1 := ⟨hv,h.2.1⟩
  have h₁ := visit_le (show Box B w from ⟨hw,h.1⟩) hv'
  have h₂ := visit_le hv' hc
  dsimp only [cancelRun]
  omega


def solveCost (n B C : ℕ) := n * (2*(C+n*(5*visitBound B))+15*visitBound B)

private theorem solve_step {n W A I U l r s f : ℕ} (hw : W ≤ C) (ha : A ≤ 5*visitBound B)
    (hi : I ≤ solveCost n B (C+5*visitBound B)) (hu : U ≤ C)
    (hl : l ≤ visitBound B) (hr : r ≤ visitBound B)
    (hs : s ≤ visitBound B) (hf : f ≤ visitBound B) :
    W+A+I+U+4*l+4*r+s+f ≤ solveCost (n+1) B C := by
  unfold solveCost at *
  ring_nf at hi ⊢
  omega

theorem solveRun_cost (hs : Resources N m B f a) (hm : m ≤ B) (hN : N ≤ B)
    (h : Path N f n P) (he : ∀ z, (g z).1 = P (f z))
    (hc : ∀ z, Box B z → Argument N f a (f z) → (g z).2 ≤ C) :
    (solveRun n g (P a)).2 ≤ solveCost n B C := by
  induction n generalizing P g C with
  | zero => simp [solveRun,solveCost]
  | succ n ih =>
    let w := g (basis n)
    let g' := fun z => cancelRun w.1 (g z)
    let P' := fun y => Elimination.cancel (P (f (basis n))) (P y)
    have hw : w.1 = P (f (basis n)) := he _
    have he' (z) : (g' z).1 = P' (f z) := by
      simp only [g',cancelRun,hw,he,P',Elimination.cancel]
    have proj {y} (hy : Argument N f a y) : Box B (P y) :=
      ⟨(hs.calls h y hy).1.trans hm,(hs.calls h y hy).2⟩
    have hw' : Box B w.1 := by rw [hw]; exact proj (.column n h.le)
    have hc' (z) (hz : Box B z) (hy : Argument N f a (f z)) :
        (g' z).2 ≤ C+5*visitBound B := by
      have hcan : CancelBound B w.1 (g z).1 := by
        rw [hw,he]; exact hs.cancels h _ hy
      exact (cancelRun_cost hcan hw'.len (by rw [he]; exact (proj hy).len)).trans
        (Nat.add_le_add_right (hc z hz hy) _)
    have hi := ih (P := P') h.step he' hc'
    have hu : (solveRun n g' (P' a)).1 = partialSolution n f P' a := by
      rw [solveRun_eq]
      unfold partialSolution
      simp only [he']
    have hup := hs.solutions h.step
    have hu' : Box B (partialSolution n f P' a) :=
      ⟨hup.1.le.trans (h.step.le.trans hN),hup.2⟩
    have heBox : Box B (basis n) :=
      ⟨(basis_length _).le.trans (h.le.trans hN),(hs.recoveries h).1⟩
    have hW := hc _ heBox (.column n h.le)
    have hU := hc _ hu' (.recover h.step)
    have hA : (cancelRun w.1 (P a,0)).2 ≤ 5*visitBound B := by
      have hcan : CancelBound B w.1 (P a) := by rw [hw]; exact hs.cancels h _ .target
      simpa only [Nat.zero_add] using
        cancelRun_cost (v := (P a,0)) hcan hw'.len (proj .target).len
    have hT : (cancelRun w.1 (P a,0)).1 = P' a := by
      dsimp only [cancelRun]
      rw [hw]
      rfl
    have hv : Box B (g (partialSolution n f P' a)).1 := by
      rw [he]; exact proj (.recover h.step)
    obtain ⟨_,_,_,_,_,_,hscaled,_⟩ := hs.recoveries h
    have hs' : Box B (scale (factor w.1 (P a) -
        factor w.1 (g (partialSolution n f P' a)).1) (basis n)) :=
      ⟨by rw [scale,List.length_map]; exact heBox.len,by rw [hw,he]; exact hscaled⟩
    rw [solveRun]
    dsimp only
    dsimp only [w,g'] at hT hu
    rw [hT,hu]
    exact solve_step hW hA hi hU (visit_le hw' (proj .target))
      (visit_le hw' hv) (visit_le heBox heBox) (visit_le hu' hs')

end PlanarHgas.DenseRat.Binary
