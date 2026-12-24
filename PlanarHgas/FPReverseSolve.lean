import PlanarHgas.FPReverseTaylor
import PlanarHgas.HermiteFP
import PlanarHgas.DenseResiduePowers

/-! The linear congruence for the residue representative. Separability
gives both injectivity and consistency for rational elimination. -/

namespace PlanarHgas.BitModel

open DenseRat DenseRat.Binary DenseRat.Elimination Polynomial
open private derivativeMul from PlanarHgas.DenseResiduePowers

private def resOp (d p : Coefs) := rem (mul p (deriv d)) d

private theorem res_system {a d : Coefs} (hs : (poly d).Separable) {b : ℕ}
    (hf : Columns (deg d) b (resOp d)) (ha : Fits b (rem a d)) :
    System (deg d) b (resOp d) (rem a d) := by
  let D := poly d
  have hd : D ≠ 0 := hs.ne_zero
  obtain ⟨u,v,he⟩ := hs
  change u * D + v * D.derivative = 1 at he
  refine ⟨hf,ha,derivativeMul D,?_,?_,?_⟩
  · intro x
    rw [resOp,poly_rem,poly_mul,poly_deriv]
    rfl
  · intro p hp hz
    change (p * D.derivative) % D = 0 at hz
    rw [mem_degreeLT,deg_eq,← degree_eq_natDegree hd] at hp
    apply eq_zero_of_dvd_of_degree_lt _ hp
    obtain ⟨w,hw⟩ := EuclideanDomain.mod_eq_zero.mp hz
    refine ⟨p*u+v*w,?_⟩
    linear_combination -p * he + v * hw
  · refine ⟨(poly a * v) % D,?_,?_⟩
    · rw [mem_degreeLT,deg_eq,← degree_eq_natDegree hd]
      exact degree_mod_lt _ hd
    rw [poly_rem]
    change (((poly a * v) % D) * D.derivative) % D = poly a % D
    apply Polynomial.mod_eq_of_dvd_sub
    refine ⟨-(poly a * u) - ((poly a * v) / D) * D.derivative,?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    linear_combination poly a * he

variable {A : Type} [Width A] {a d : A → Coefs}

theorem FP.residueRep (ha : FP a) (hd : FP d) (hs : ∀ x, (poly (d x)).Separable) :
    FP (fun x => DenseRat.residueRep (a x) (d x)) := by
  let v := fun x => (d x).take (deg (d x))
  have hv : FP v := hd.take (deg_fp.comp hd)
  have hl (x : A) : (v x).length = deg (d x) := by
    simp only [v,List.length_take,min_eq_left (deg_le_length _)]
  have hf : FP (fun t : A × Coefs => resOp (d t.1) t.2) :=
    rem_fp.comp ((mul_fp.comp (FP.id.snd.pair (deriv_fp.comp (hd.comp FP.id.fst)))).pair
      (hd.comp FP.id.fst))
  have hy := rem_fp.comp (ha.pair hd)
  obtain ⟨q,hq⟩ := hf.output
  obtain ⟨r,hr⟩ := hy.output
  obtain ⟨p,hp⟩ := (Small.denseDeg.compFP hd).bound
  let c := q.comp (X+coefsCost (p+1)) + r + 1
  obtain ⟨w,hw⟩ := eliminationBits_poly
    (show Poly (fun x => p.eval x) from ⟨p,fun _ => rfl⟩)
    (show Poly (fun x => c.eval x) from ⟨c,fun _ => rfl⟩)
  have hdim (x : A) : (v x).length ≤ (p+w).eval (bits x) := by
    rw [hl,eval_add]
    exact (hp x).trans (Nat.le_add_right ..)
  have hProg : Program (fun x => resOp (d x)) (fun x => rem (a x) (d x)) v (p+w) := by
    refine ⟨hf,hy,hv,hdim,?_⟩
    intro x
    refine ⟨(v x).length,hdim x,?_⟩
    rw [hl]
    have hfit : Fits (c.eval (bits x)) (rem (a x) (d x)) := by
      unfold c
      rw [eval_add,eval_one,eval_add]
      exact (coefs_box (hr x)).fit.mono (Nat.add_le_add_right (Nat.le_add_left ..) _)
    have hcol : Columns (deg (d x)) (c.eval (bits x)) (resOp (d x)) := by
      intro j hj
      have hb : Box ((p+1).eval (bits x)) (basis j) := by
        rw [eval_add,eval_one]
        exact ⟨by rw [basis_length]; exact Nat.succ_le_succ (hj.le.trans (hp x)),
          (basis_fits _).mono (Nat.succ_pos _)⟩
      have hq' := hq (x,basis j)
      have hb' := (coefs_box hq').fit
      apply hb'.mono
      simp only [c,eval_add,eval_one,eval_comp,eval_X,bits_pair]
      exact Nat.add_le_add_right ((poly_mono q (Nat.add_le_add_left (coefs_le hb) _)).trans
        (Nat.le_add_right ..)) _
    have hm (z : Coefs) := rem_length z ((lc_ne_zero_iff _).mpr (hs x).ne_zero)
    refine (res_system (hs x) hcol hfit).resources (hm _) (fun _ _ => hm _) ?_
    conv_rhs => rw [eval_add,← hw]
    exact (eliminationBits_mono (hp x) le_rfl).trans (Nat.le_add_left ..)
  apply hProg.solve_fp.congr
  intro x
  rw [hl]
  rfl

end PlanarHgas.BitModel
