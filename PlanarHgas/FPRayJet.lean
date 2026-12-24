import PlanarHgas.FPDenseSturm
import PlanarHgas.FPUnary
import PlanarHgas.RaySturm

/-! Cost of successive derivatives and the running sum of their squares.
The derivative raises the coefficient budget by at most the initial
degree plus one. Its list length never increases. -/
namespace PlanarHgas.BitModel
open DenseRat DenseRat.Binary DenseRat.Elimination Polynomial RayTest
open private weigh_len from PlanarHgas.FPDenseEval

theorem derivative_length (p : Coefs) : (DenseRat.deriv p).length ≤ p.length := by
  cases p with
  | nil => exact le_rfl
  | cons a p => rw [DenseRat.deriv,weigh_len,List.length_cons]; omega

theorem jet_box {p : Coefs} {m k n : ℕ} (hp : Box m p) (hk : k ≤ n) :
    Box (m+n*(m+1)) (RayTest.diff p k) := by
  have h (i : ℕ) : (RayTest.diff p i).length ≤ m ∧
      Data m (m+i*(m+1)) (RayTest.diff p i) := by
    induction i with
    | zero => simpa [RayTest.diff] using And.intro hp.len hp.data
    | succ i ih =>
      rw [RayTest.diff,Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
      exact ⟨(derivative_length _).trans ih.1,ih.2.deriv⟩
  obtain ⟨hl,hd⟩ := h k
  exact ⟨hl.trans (Nat.le_add_right ..),hd.fits.mono (by gcongr)⟩

def jetStep (t : Coefs × Coefs) : Coefs × Coefs :=
  (DenseRat.deriv t.1,DenseRat.add t.2 (DenseRat.mul t.1 t.1))

theorem jetStep_fp : FP jetStep :=
  (deriv_fp.comp FP.id.fst).pair
    (add_fp.comp (FP.id.snd.pair (mul_fp.comp (FP.id.fst.pair FP.id.fst))))


theorem jet_iterate (p : Coefs) (n : ℕ) :
    jetStep^[n] (p,[]) = (RayTest.diff p n,squares p n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,squares]
    simp only [jetStep,RayTest.diff,Function.iterate_succ_apply']

theorem squares_box {p : Coefs} {m k n : ℕ} (hp : Box m p) (hk : k ≤ n) :
    Box (1+n*(growth (m+n*(m+1))+1)) (squares p k) := by
  let r := growth (m+n*(m+1))
  have h (i : ℕ) (hi : i ≤ n) : Box (1+i*(r+1)) (squares p i) := by
    induction i with
    | zero => rw [squares]; exact Box.nil (by omega)
    | succ i ih =>
      have hx := jet_box (k := i) (n := n) hp (by omega)
      rw [squares,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc]
      exact (ih (by omega)).add (hx.mul hx)
  exact (h k hk).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)

variable {A : Type} [Width A] {f : A → Coefs} {n : A → ℕ}

theorem FP.degree (hf : FP f) : Small (fun a => deg (f a)) := by
  obtain ⟨p,hp⟩ := hf.output
  exact ⟨deg_fp.comp hf,p,fun x => (deg_le_length _).trans ((length_le _).trans (hp x))⟩


theorem FP.jet [HasFuel A] (hf : FP f) (hn : Small n) :
    FP (fun x => (RayTest.diff (f x) (n x),squares (f x) (n x))) := by
  obtain ⟨p,hp⟩ := hf.output
  obtain ⟨q,hq⟩ := hn.bound
  let d := p+1+q*(p+1+1)
  let r := 1+q*(growthPoly d+1)
  apply (hn.fp.iterate (hf.pair (.const [])) (jetStep_fp.comp FP.id.snd)
    q (coefsCost d + coefsCost r) hq ?_).congr
  · exact fun x => jet_iterate _ _
  intro x k hk
  have hd : Box (d.eval (bits x)) (RayTest.diff (f x) k) := by
    simpa only [d,eval_mul,eval_add,eval_one] using
      jet_box (coefs_box (hp x)) (hk.trans (hq x))
  have hs : Box (r.eval (bits x)) (squares (f x) k) := by
    simpa only [r,d,eval_mul,eval_add,eval_one,eval_growthPoly] using
      squares_box (coefs_box (hp x)) (hk.trans (hq x))
  change bits (jetStep^[k] (f x,[])) ≤ _
  rw [jet_iterate,bits_pair,eval_add]
  exact Nat.add_le_add (coefs_le hd) (coefs_le hs)

end PlanarHgas.BitModel
