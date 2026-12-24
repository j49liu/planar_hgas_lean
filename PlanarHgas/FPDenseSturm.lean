import PlanarHgas.FPDenseChain
import PlanarHgas.FPFields

/-! Gcd, separability, and the full-line Sturm sign queries in FP. -/
namespace PlanarHgas.BitModel
open DenseRat
open private gcdAux from PlanarHgas.DenseDiv

theorem gcd_fp : FP (fun t : Coefs × Coefs => DenseRat.gcd t.1 t.2) := by
  have hr := DenseChain.run_fp.comp ((FP.id (A := Coefs × Coefs)).snd.pair FP.id.fst)
  apply (trim_fp.comp hr.fst.fst).congr
  rintro ⟨a,b⟩
  exact congrArg trim (DenseChain.exact_run (deg a+1) b a 0 1).1

theorem separable_fp : FP DenseRat.separable := by
  have h := gcd_fp.comp (FP.id.pair deriv_fp)
  apply (((lc_fp.comp h).qeq (.const 0)).cond (.const false)
    ((deg_fp.comp h).neq (.const 0))).congr
  intro a
  simp only [separable,decide_eq_true_eq]
  split <;> simp_all only [ne_eq,not_true_eq_false,not_false_eq_true,false_and,true_and,
    decide_false]

theorem squarefreePart_fp : FP squarefreePart :=
  quot_fp.comp (FP.id.pair (gcd_fp.comp (FP.id.pair deriv_fp)))

theorem sturmRun_fp : FP (fun t : Coefs × Coefs => Sturm.run (deg t.2+1) t.1 t.2) := by
  apply DenseChain.run_fp.snd.fst.congr
  rintro ⟨a,b⟩
  simpa only [zero_add,one_mul] using (DenseChain.exact_run (deg b+1) a b 0 1).2

theorem query_fp : FP (fun t : Coefs × Coefs => Sturm.query t.1 t.2) :=
  sturmRun_fp.comp (FP.id.fst.pair (mul_fp.comp ((deriv_fp.comp FP.id.fst).pair FP.id.snd)))

theorem rootFree_fp : FP Sturm.rootFree := by
  have h := query_fp.comp (FP.id.pair (.const [1]))
  apply ((lc_fp.qeq (.const 0)).cond (.const false) (h.ieq (.const 0))).congr
  intro a
  simp only [Sturm.rootFree,decide_eq_true_eq]
  split <;> simp_all only [ne_eq,not_true_eq_false,not_false_eq_true,false_and,true_and,
    decide_false]

theorem positive_fp : FP (fun t : Coefs × Coefs => Sturm.positive t.1 t.2) :=
  query_fp.iadd (query_fp.comp (FP.id.fst.pair (mul_fp.comp (FP.id.snd.pair FP.id.snd))))

theorem negativeAtRoots_fp : FP (fun t : Coefs × Coefs => Sturm.negativeAtRoots t.1 t.2) := by
  have hh := (value_fp.comp (FP.id.pair (.const 0))).qlt (.const 0)
  have hl := positive_fp.comp (FP.id.fst.pair (neg_fp.comp FP.id.snd))
  have hr := (FP.const 2).imul (query_fp.comp ((FP.id (A := Coefs × Coefs)).fst.pair (.const [1])))
  apply (((lc_fp.comp FP.id.fst).qeq (.const 0)).cond ((hh.and rootFree_fp).comp FP.id.snd)
    (hl.ieq hr)).congr
  simp [Sturm.negativeAtRoots]

end PlanarHgas.BitModel
