import PlanarHgas.FPLatticeRound

/-! The adjacent-pair scan tests all positions and picks the first exchange.
The bit bounds and the correctness proof also cover the case of no exchange. -/
namespace PlanarHgas.BitModel.Relation
open Lattice Polynomial

def test (p : MatrixList) (x y : Coefs) :=
  let u := (stage (p,x) p.length).2
  let v := (stage (p,y) p.length).2
  let r := projected u v
  decide (2 * dotQ r r < dotQ u u)

theorem test_fp : FP (fun t : MatrixList × Coefs × Coefs => test t.1 t.2.1 t.2.2) := by
  let T := MatrixList × Coefs × Coefs
  have hu := residual_fp.comp ((FP.id (A := T)).fst.pair FP.id.snd.fst)
  have hv := residual_fp.comp ((FP.id (A := T)).fst.pair FP.id.snd.snd)
  have hr := projected_fp.comp (hu.pair hv)
  exact ((FP.const 2).qmul (dotQ_fp.comp (hr.pair hr))).qlt (dotQ_fp.comp (hu.pair hu))

def exchange (p : MatrixList) (x y : Coefs) (t : MatrixList) : Option MatrixList :=
  if test p x y then some (p ++ shortenQ (p++[x],y) :: x :: t) else none

theorem exchange_fp : FP (fun t : MatrixList × Coefs × Coefs × MatrixList =>
    exchange t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  let T := MatrixList × Coefs × Coefs × MatrixList
  have hx := (FP.id (A := T)).snd.fst
  have hy := (FP.id (A := T)).snd.snd.fst
  have hp := (FP.id (A := T)).fst
  have hz := shortenQ_fp.comp ((hp.append (hx.cons (.const []))).pair hy)
  exact (test_fp.comp (hp.pair (hx.pair hy))).cond
    (hp.append (hz.cons (hx.cons FP.id.snd.snd.snd))).some (.const none)

def attempt (p xs : MatrixList) : Option MatrixList :=
  (uncons xs).elim none fun u =>
    (uncons u.2).elim none fun v => exchange p u.1 v.1 v.2

def action (x : MatrixList × ℕ) := attempt (x.1.take x.2) (x.1.drop x.2)

theorem action_fp : FP action := by
  have h : FP (fun t : MatrixList × MatrixList => attempt t.1 t.2) :=
    FP.id.snd.uncons.option (.const none) (FP.id.snd.snd.uncons.option (.const none)
      (exchange_fp.comp (FP.id.fst.fst.fst.pair (FP.id.fst.snd.fst.pair FP.id.snd))))
  exact h.comp ((FP.id.fst.take FP.id.snd).pair (FP.id.fst.drop FP.id.snd))

def pick (a b : Option MatrixList) := a.elim b some

theorem pick_fp : FP (fun l : List (Option MatrixList) => l.foldr pick none) := by
  apply FP.foldr (f := pick) (z := none)
    (FP.id.fst.option FP.id.snd FP.id.snd.some) (X+1)
  intro xs
  rw [eval_add,eval_one,eval_X]
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases a <;> simp only [List.foldr_cons,bits_cons,pick,Option.elim_none,Option.elim_some] <;> omega

def updateFrom (p xs : MatrixList) :=
  ((List.range' p.length xs.length).map (fun i => action (p++xs,i))).foldr pick none

def update (xs : MatrixList) := updateFrom [] xs

theorem update_fp : FP update := by
  have hn := (FP.id (A := MatrixList)).length.range X (fun _ => by rw [eval_X]; exact length_le _)
  apply (pick_fp.comp (hn.mapWith action_fp)).congr
  simp [update,updateFrom,List.range_eq_range']

theorem updateFrom_cons (p xs : MatrixList) (x : Coefs) :
    updateFrom p (x::xs) = pick (attempt p (x::xs)) (updateFrom (p++[x]) xs) := by
  simp only [updateFrom,List.length_cons,List.range'_succ,List.map_cons,List.foldr_cons,
    List.length_append,List.append_assoc,List.singleton_append]
  rw [action]
  simp

variable {m : ℕ} {p xs : List (Vec m)} {x y : Vec m}

theorem test_eq (hx : Good p x) (hy : Good p y) :
    test (matrix p) (encode x) (encode y) = dropTest p x y := by
  unfold test
  have hx' := residual_eq hx
  have hy' := residual_eq hy
  unfold data at hx' hy'
  dsimp only
  rw [hx',hy',projected_eq,dotQ_eq,dotQ_eq]
  rfl

private theorem updateFrom_eq (hi : ∀ z ∈ p++xs, Integral z) (hg : 0 < gram (p++xs)) :
    updateFrom (matrix p) (matrix xs) =
      (seek p xs).map (fun z => matrix (z.1 ++ replace z.1 z.2.1 z.2.2.1 :: z.2.1 :: z.2.2.2)) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    change updateFrom (matrix p) (encode x :: matrix xs) = _
    rw [updateFrom_cons]
    have he : p++[x]++xs = p++x::xs := by simp
    have hp : 0 < gram (p++[x]++xs) := by rwa [he]
    have ha : ∀ z ∈ p++[x]++xs, Integral z := by rwa [he]
    have he' : matrix p ++ [encode x] = matrix (p++[x]) := by simp [matrix]
    rw [he',ih ha hp]
    cases xs with
    | nil => rfl
    | cons y xs =>
      rw [gram_append] at hp hg
      have hx := hi x (by simp)
      have hy := hi y (by simp)
      have hx' : Good p x := ⟨fun z hz => hi z (List.mem_append_left _ hz),
        pos_of_mul_pos_left hg (gram_nonneg _),hx⟩
      have hy' : Good (p++[x]) y := ⟨fun z hz => ha z (List.mem_append_left _ hz),
        pos_of_mul_pos_left hp (gram_nonneg _),hy⟩
      have hy'' : Good p y := ⟨hx'.1,hx'.2.1,hy⟩
      have hq : shortenQ (matrix p ++ [encode x],encode y) = encode (replace p x y) := by
        rw [he']
        exact shortenQ_eq hy'
      change pick (exchange (matrix p) (encode x) (encode y) (matrix xs)) _ = _
      rw [exchange,test_eq hx' hy'',hq,seek]
      split
      · simp [pick,matrix]
      · rfl

theorem update_eq (hi : ∀ z ∈ xs, Integral z) (hg : 0 < gram xs) :
    update (matrix xs) = (step xs).map matrix := by
  rw [update,show ([]:MatrixList) = matrix ([]:List (Vec m)) from rfl,
    updateFrom_eq (p := []) (xs := xs) hi hg,step]
  cases seek [] xs <;> rfl

end PlanarHgas.BitModel.Relation
