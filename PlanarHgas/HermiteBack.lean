import PlanarHgas.HermitePivots

/-! Pop one pivot per step and recover the solution from low to high
degree. Both passes use ordinary list folds, with no function-valued
data in the binary model. -/

namespace PlanarHgas.DenseRat.Binary

open BitModel Elimination Polynomial

variable {A : Type} [Width A] {f : A → Coefs → Coefs} {y v : A → Coefs} {p : ℕ[X]}

abbrev BackState := List Coefs × Coefs

def back (F : Coefs → Coefs) (a w : Coefs) (ws : List Coefs) (u : Coefs) :=
  let c := factor w (project ws a) - factor w (project ws (F u))
  add u (scale c (basis u.length))

def pop (f : A → Coefs → Coefs) (y : A → Coefs) (t : A × ℚ × BackState) : BackState :=
  (uncons t.2.2.1).elim t.2.2 fun z => (z.2,back (f t.1) (y t.1) z.1 z.2 t.2.2.2)

theorem Program.pop_fp (hs : Program f y v p) : FP (pop f y) := by
  let T := (A × ℚ × BackState) × Coefs × List Coefs
  have hu : FP (fun t : T => t.1.2.2.2) := FP.id.fst.snd.snd.snd
  have hw : FP (fun t : T => t.2.1) := FP.id.snd.fst
  have hv : FP (fun t : T => t.2.2) := FP.id.snd.snd
  have ha := project_fp.comp (hv.pair (hs.target.comp FP.id.fst.fst))
  have hb := project_fp.comp (hv.pair (hs.op.comp (FP.id.fst.fst.pair hu)))
  have hc := (factor_fp.comp (hw.pair ha)).qsub (factor_fp.comp (hw.pair hb))
  have hx := add_fp.comp (hu.pair (scale_fp.comp (hc.pair (basis_fp.comp hu))))
  exact FP.id.snd.snd.fst.uncons.option FP.id.snd.snd (hv.pair hx)

def state (F : Coefs → Coefs) (a : Coefs) (N j : ℕ) : BackState :=
  let s := pivots F N (N-j)
  (s,partialSolution j F (project s) a)

omit [Width A] in
private theorem pop_state (f : A → Coefs → Coefs) (y : A → Coefs) (x : A)
    (z : ℚ) (N j : ℕ) (h : j+1 ≤ N) :
    pop f y (x,z,state (f x) (y x) N j) = state (f x) (y x) N (j+1) := by
  let ws := pivots (f x) N (N-(j+1))
  let w := project ws (f x (basis j))
  have he : pivots (f x) N (N-j) = w :: ws := by
    rw [show N-j = N-(j+1)+1 by omega,pivots]
    rw [show N-(N-(j+1)+1) = j by omega]
  have hl : (partialSolution j (f x) (project (w::ws)) (y x)).length = j := solve_length ..
  dsimp only [state]
  rw [he]
  change (ws,back (f x) (y x) w ws (partialSolution j (f x) (project (w::ws)) (y x))) =
    (ws,partialSolution (j+1) (f x) (project ws) (y x))
  rw [back,hl]
  unfold partialSolution
  rw [solve_succ j]
  rfl

omit [Width A] in
theorem pop_eq (f : A → Coefs → Coefs) (y : A → Coefs) (x : A) {N : ℕ} (s : Coefs)
    (h : s.length ≤ N) :
    fold (pop f y) x (pivots (f x) N N,[]) s = state (f x) (y x) N s.length := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    rw [List.length_cons] at h
    change pop f y (x,z,fold (pop f y) x (pivots (f x) N N,[]) s) = _
    rw [ih (by omega)]
    exact pop_state f y x z N s.length h

theorem Program.solve_fp (hs : Program f y v p) :
    FP (fun x => linearSolve (v x).length (f x) (y x)) := by
  have hb := hs.pivots_fp.pair (FP.const ([]:Coefs))
  have h : FP (fun x => fold (pop f y) x
      (pivots (f x) (v x).length (v x).length,[]) (v x)) := by
    apply FP.reduce hs.clock hb hs.pop_fp (p*(coefsCost p+1)+coefsCost p)
    intro x s ht
    obtain ⟨m,hm,hr⟩ := hs.res x
    have hk := Nat.sub_le (v x).length s.length
    rw [pop_eq _ _ _ s ht.length_le,state,bits_pair,eval_add,eval_mul,eval_add,eval_one]
    apply Nat.add_le_add
    · exact (pivots_bits hr hm hk).trans
        (Nat.mul_le_mul (hk.trans (hs.dim x)) (by simp [coefsCost]))
    · have hp := pivots_path (f x) hk
      rw [Nat.sub_sub_self ht.length_le] at hp
      have hu := hr.solutions hp
      exact coefs_le ⟨hu.1.le.trans (ht.length_le.trans (hs.dim x)),hu.2⟩
  apply h.snd.congr
  intro x
  rw [pop_eq _ _ _ _ le_rfl,state,Nat.sub_self]
  rfl

end PlanarHgas.DenseRat.Binary
