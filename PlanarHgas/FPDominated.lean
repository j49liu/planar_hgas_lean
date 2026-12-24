import PlanarHgas.FPRayJet
import PlanarHgas.FPLogic
import PlanarHgas.FPIndex
import PlanarHgas.FPSquareRoot

/-! Testing local domination by the absolute angular component. -/
namespace PlanarHgas.BitModel
open DenseRat RayTest Polynomial

theorem nonpositive_fp : FP RayTest.nonpositive := by
  have ha := (signQ_fp.comp lc_fp).ile (.const 0)
  have hb := (signQ_fp.comp (lc_fp.qmul (paritySign_fp.comp deg_fp))).ile (.const 0)
  have hc := (lc_fp.comp deriv_fp).qeq (.const 0)
  have hd := (positive_fp.comp (deriv_fp.pair FP.id)).ieq (.const 0)
  apply (ha.and (hb.and (hc.or hd))).congr
  intro x
  simp [RayTest.nonpositive,imp_iff_not_or]

theorem nonpositiveAtZeros_fp :
    FP (fun t : Coefs × Coefs => nonpositiveAtZeros t.1 t.2) := by
  apply (((lc_fp.comp FP.id.fst).qeq (.const 0)).cond
    (nonpositive_fp.comp FP.id.snd) (positive_fp.ieq (.const 0))).congr
  intro t
  simp [nonpositiveAtZeros]

variable {A : Type} [Width A] {n : A → ℕ}

theorem Small.range [HasFuel A] (hn : Small n) : FP (fun x => List.range (n x)) := by
  obtain ⟨p,hp⟩ := hn.bound
  exact hn.fp.range p hp

theorem Small.min {f : A → ℕ} (hn : Small n) (hf : FP f) :
    Small (fun x => min (n x) (f x)) := by
  obtain ⟨p,hp⟩ := hn.bound
  exact ⟨hn.fp.nmin hf,p,fun x => (min_le_left ..).trans (hp x)⟩


theorem FP.atOrder [HasFuel A] {p q : A → Coefs} (hp : FP p) (hq : FP q)
    (hn : Small n) : FP (fun x => RayTest.atOrder (p x) (q x) (n x)) := by
  have a := hp.jet hn
  have b := hq.jet (hn.add (.const 1))
  have h := add_fp.comp (a.snd.pair b.snd)
  have hw := scale_fp.comp ((paritySign_fp.comp hn.fp).pair a.fst)
  exact (nonpositiveAtZeros_fp.comp (h.pair a.fst)).and (nonpositiveAtZeros_fp.comp (h.pair hw))

theorem dominated_fp : FP (fun t : Coefs × Coefs => dominated t.1 t.2) := by
  have hd : Small (fun t : Coefs × Coefs => deg t.1 + 1) := FP.id.fst.degree.add (.const 1)
  have h : FP (fun x : (Coefs × Coefs) × ℕ =>
      atOrder x.1.1 x.1.2 (min (deg x.1.1) x.2)) :=
    FP.id.fst.fst.atOrder FP.id.fst.snd (FP.id.fst.fst.degree.min FP.id.snd)
  apply (FP.id.all.comp (hd.range.mapWith h)).congr
  intro t
  have he : (List.range (deg t.1 + 1)).map
      (fun i => atOrder t.1 t.2 (min (deg t.1) i)) =
      (List.range (deg t.1 + 1)).map (atOrder t.1 t.2) := by
    apply List.map_congr_left
    intro i hi
    rw [min_eq_right (Nat.le_of_lt_succ (List.mem_range.mp hi))]
  rw [he, List.all_map]
  rfl

end PlanarHgas.BitModel
