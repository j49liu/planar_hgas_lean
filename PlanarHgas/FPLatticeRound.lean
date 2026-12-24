import PlanarHgas.FPLatticeStage

/-! Recover all rounded coefficients in reverse order and subtract
the recorded integer combination. -/

namespace PlanarHgas.BitModel.Relation
open Lattice Polynomial

def rounded (z : Input) (ks : List ℤ) : List ℤ :=
  (uncons z.1).elim [] fun a =>
    round (quotient a.1 (difference z.2 ks a.2)) :: ks

theorem rounded_fp : FP (fun t : Input × List ℤ => rounded t.1 t.2) := by
  have h : FP (fun t : (Input × List ℤ) × Coefs × MatrixList =>
      difference t.1.1.2 t.1.2 t.2.2) :=
    difference_fp.comp (FP.id.fst.fst.snd.pair (FP.id.fst.snd.pair FP.id.snd.snd))
  exact FP.id.fst.fst.uncons.option (.const [])
    ((round_rat_fp.comp (quotient_fp.comp (FP.id.snd.fst.pair h))).cons FP.id.fst.snd)

def reconstruct (t : Input × ℕ × List ℤ) :=
  protect integerBits t.1 [] (rounded (stage t.1 t.2.1) t.2.2)

theorem reconstruct_fp : FP reconstruct :=
  (protect_fp integerBits_poly []).comp (FP.id.fst.pair
    (rounded_fp.comp ((stage_fp.comp (FP.id.fst.pair FP.id.snd.fst)).pair FP.id.snd.snd)))

def integers (t : Input) := fold reconstruct t [] (List.range t.1.length)

theorem integers_fp : FP integers := by
  have hv : FP (fun t : Input => List.range t.1.length) :=
    FP.id.fst.length.range X (fun _ => by rw [eval_X]; exact (length_le _).trans (Nat.le_add_right _ _))
  obtain ⟨p,hp⟩ := integerBits_poly
  apply FP.reduce hv (.const []) reconstruct_fp p
  intro x s _
  rw [← hp]
  cases s with
  | nil => exact Nat.zero_le _
  | cons k s => exact protect_bound (d₀ := ([]:List ℤ)) rfl _ _ _

variable {m : ℕ} {p xs : List (Vec m)} {v : Vec m}

private theorem reconstruct_eq (hg : Good (p++xs) v) :
    fold reconstruct (data (p++xs) v) [] (List.range' p.length xs.length) =
      integersAt p xs v := by
  induction xs generalizing p with
  | nil => simp [fold,integersAt,Lattice.coeffs]
  | cons x xs ih =>
    have he : (p++[x])++xs = p++x::xs := by simp
    have ht := ih (p := p++[x]) (by rwa [he])
    rw [he,List.length_append,List.length_singleton] at ht
    rw [List.length_cons,List.range'_succ]
    change reconstruct (data (p++x::xs) v,p.length,
      fold reconstruct (data (p++x::xs) v) [] (List.range' (p.length+1) xs.length)) = _
    rw [ht,reconstruct]
    dsimp only
    rw [stage_eq hg]
    have hround :
        rounded (stateAt p (x::xs) v) (integersAt (p++[x]) xs v) = integersAt p (x::xs) v := by
      change round (quotient (encode (residual p x)) (difference (encode (residual p v))
        (integersAt (p++[x]) xs v) (matrix (xs.map (residual p))))) ::
        integersAt (p++[x]) xs v = _
      rw [difference_eq,quotient_eq,integersAt,integersAt,coeffs_snoc]
    rw [hround,protect,if_pos (integer_width hg le_rfl)]

theorem integers_eq (hg : Good xs v) : integers (data xs v) = Lattice.coeffs xs v := by
  have he : residual ([] : List (Vec m)) = id := funext residual_nil
  have h := reconstruct_eq (p := []) (xs := xs) (v := v) hg
  simp only [List.nil_append,List.length_nil,integersAt,he,List.map_id,id_eq] at h
  change fold reconstruct (data xs v) [] (List.range (matrix xs).length) = _
  rw [matrix_length,List.range_eq_range']
  exact h

def shortenQ (t : Input) := difference t.2 (integers t) t.1

theorem shortenQ_fp : FP shortenQ :=
  difference_fp.comp (FP.id.snd.pair (integers_fp.pair FP.id.fst))

theorem shortenQ_eq (hg : Good xs v) : shortenQ (data xs v) = encode (shorten xs v) := by
  rw [shortenQ,integers_eq hg]
  exact difference_eq _ _ _

end PlanarHgas.BitModel.Relation
