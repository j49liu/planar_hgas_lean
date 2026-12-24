import PlanarHgas.FPLatticeSize

/-! Compute the residuals after any prefix of an integral basis. -/

namespace PlanarHgas.BitModel.Relation
open Lattice Polynomial

def advance (t : Input) : Input :=
  (uncons t.1).elim t fun u => (u.2.map (projected u.1),projected u.1 t.2)

theorem advance_fp : FP advance :=
  FP.id.fst.uncons.option FP.id
    ((FP.id.snd.snd.mapWith (projected_fp.comp (FP.id.fst.snd.fst.pair FP.id.snd))).pair
      (projected_fp.comp (FP.id.snd.fst.pair FP.id.fst.snd)))

def safeStep (t : Input) (z : Input) := protect stageBits t ([],[]) (advance z)

def stage (t : Input) (k : ℕ) := (safeStep t)^[min t.1.length k] t

theorem stage_fp : FP (fun t : Input × ℕ => stage t.1 t.2) := by
  have hs : FP (fun t : (Input × ℕ) × Input => safeStep t.1.1 t.2) :=
    (protect_fp stageBits_poly ([],[])).comp (FP.id.fst.fst.pair (advance_fp.comp FP.id.snd))
  have hn : FP (fun t : Input × ℕ => min t.1.1.length t.2) := FP.id.fst.fst.length.nmin FP.id.snd
  obtain ⟨p,hp⟩ := stageBits_poly
  apply hn.iterate FP.id.fst hs X (X+p)
  · intro t
    rw [eval_X]
    exact (min_le_left _ _).trans ((length_le _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  intro t k _
  rw [eval_add,eval_X]
  cases k with
  | zero => exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact (protect_bound (d₀ := (([],[]) : Input)) rfl _ _ _).trans
      (((hp _).le.trans (poly_mono p (Nat.le_add_right _ _))).trans (Nat.le_add_left _ _))

variable {m : ℕ} {p xs : List (Vec m)} {v : Vec m}

private theorem advance_eq (p xs : List (Vec m)) (x v : Vec m) :
    advance (stateAt p (x::xs) v) = stateAt (p++[x]) xs v := by
  have h : residual (p++[x]) = proj (residual p x) ∘ residual p :=
    funext (residual_snoc p x)
  change ((matrix (xs.map (residual p))).map (projected (encode (residual p x))),
    projected (encode (residual p x)) (encode (residual p v))) = _
  simp only [stateAt,data,matrix,List.map_map,Function.comp_def,projected_eq,h]

theorem stage_eq (hg : Good (p++xs) v) :
    stage (data (p++xs) v) p.length = stateAt p xs v := by
  have hl : p.length ≤ (data (p++xs) v).1.length := by simp [data]
  rw [stage,min_eq_right hl]
  clear hl
  induction p using List.reverseRecOn generalizing xs with
  | nil =>
    have h : residual ([] : List (Vec m)) = id := funext residual_nil
    simp [stateAt,h]
  | append_singleton p x ih =>
    have he : p++[x]++xs = p++x::xs := by simp
    rw [List.length_append,List.length_singleton,Function.iterate_succ_apply',he]
    rw [he] at hg
    rw [ih hg,safeStep,advance_eq,protect,if_pos]
    exact stage_width (by rwa [he]) (by rw [he])

theorem residual_fp : FP (fun t : Input => (stage t t.1.length).2) :=
  (stage_fp.comp (FP.id.pair FP.id.fst.length)).snd

theorem residual_eq (hg : Good xs v) :
    (stage (data xs v) (matrix xs).length).2 = encode (residual xs v) := by
  have h := stage_eq (p := xs) (xs := []) (v := v) (by simpa)
  rw [List.append_nil] at h
  rw [matrix_length,h]
  rfl

end PlanarHgas.BitModel.Relation
