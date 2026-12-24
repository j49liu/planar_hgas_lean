import PlanarHgas.DArithmetic
import PlanarHgas.DSearch
import PlanarHgas.Gap

/-! Recover an entire count by a polynomial number of threshold
queries. Binary search increases the counting depth only once. -/
namespace PlanarHgas.BitModel
open Finset Polynomial

variable {d : ℕ} {A : Type} [Width A] [Codec A] [HasFuel A]

theorem DTime.threshold {n t : A → ℕ} {f : A × ℕ → Bool}
    (hn : FP n) (ht : FP t) (hf : DTime d f) :
    DTime (d+1) (fun a => decide (t a < votes (n a) (fun i => f (a,i) = true))) := by
  let H (a : A) := 2^(n a).size
  have hh : FP H := hn.size.powTwo
  have hl := (DTime.fp (d := d) (FP.id.snd.nlt
    (hn.comp (A := A × ℕ) FP.id.fst))).pair hf
  have hr : FP (fun x : A × ℕ =>
      !(decide (x.2 < H x.1)) && decide (x.2-H x.1 < H x.1+1-(t x.1+1))) :=
    (FP.id.snd.nlt (hh.comp FP.id.fst)).not.and
      ((FP.id.snd.nsub (hh.comp FP.id.fst)).nlt
        (((hh.nadd (.const 1)).nsub (ht.nadd (.const 1))).comp FP.id.fst))
  have hor := ((hl.map (FP.id.fst.and FP.id.snd)).pair (.fp hr)).map (FP.id.fst.or FP.id.snd)
  apply (DTime.majority (hn.size.add (.const 1)) hor).congr
  intro a
  have hb : n a ≤ H a := (Nat.size_le.mp (le_refl _)).le
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not]
  rw [pow_succ',pad_count hb]
  have := votes_le (n a) (fun i => f (a,i) = true)
  unfold H at *
  omega

theorem DTime.count {n : A → ℕ} {f : A × ℕ → Bool}
    (hn : FP n) (hf : DTime d f) :
    DTime (d+1) (fun a => votes (n a) (fun i => f (a,i) = true)) := by
  apply DTime.search hn (fun a => votes_le _ _)
  exact DTime.threshold (hn.comp FP.id.fst) FP.id.snd
    (hf.pre (FP.id.fst.fst.pair FP.id.snd))


theorem DTime.bigSum {n : A → ℕ} {f : A × ℕ → ℕ} (hn : FP n) (hf : DTime d f) :
    DTime (d+1) (fun a => ∑ i ∈ range (n a), f (a,i)) := by
  classical
  obtain ⟨p,hp⟩ := hf.output
  let m (a : A) := 2^p.eval (bits a+((n a).size+1))
  have hm : FP m := ((Small.input.add (hn.size.add (.const 1))).evaluate p).powTwo
  have bound (a : A) (i : ℕ) (hi : i < n a) : f (a,i) ≤ m a := by
    have h := (hp (a,i)).trans (poly_mono p (show bits (a,i) ≤ bits a + ((n a).size+1) by
      rw [bits_pair,bits_nat]; exact Nat.add_le_add_left (Nat.add_le_add_right
        (Nat.size_le_size hi.le) _) _))
    rw [bits_nat] at h
    exact (Nat.size_le.mp (Nat.le_of_succ_le h)).le
  have h := hm.comp (A := A × ℕ) FP.id.fst
  have pair := (DTime.fp (d := d) (FP.id.snd.nmod h)).pair
    (hf.pre (FP.id.fst.pair (FP.id.snd.ndiv h)))
  apply (DTime.count (hn.nmul hm) (pair.map (FP.id.fst.nlt FP.id.snd))).congr
  intro a
  simp only [votes,decide_eq_true_eq]
  refine (paired_sum (n a) (m a) (fun i j => if j < f (a,i) then 1 else 0)).trans ?_
  apply sum_congr rfl
  intro i hi
  have hb := bound a i (mem_range.mp hi)
  have he : (range (m a)).filter (fun j => j < f (a,i)) = range (f (a,i)) := by
    ext j
    simp
    omega
  rw [sum_boole,Nat.cast_id,he,card_range]

theorem Gap.level_one {f : A → ℤ} (h : Gap f) : DTime 1 f := by
  obtain ⟨n,g,hn,hg,e⟩ := h
  have hp := DTime.bigSum hn (DTime.fp (d := 0) hg.toNat)
  have hm := DTime.bigSum hn (DTime.fp (d := 0) hg.ineg.toNat)
  apply ((hp.pair hm).map (FP.id.fst.toInt.isub FP.id.snd.toInt)).congr
  intro a
  simp only [e,Nat.cast_sum,← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by omega)

end PlanarHgas.BitModel
