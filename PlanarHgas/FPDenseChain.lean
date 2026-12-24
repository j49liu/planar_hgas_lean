import PlanarHgas.FPDenseDiv

/-!
# The common Euclidean loop for gcd and Sturm queries

The two leading lists are consecutive remainders. The other registers
accumulate the alternating sum of endpoint differences and its next sign.
The loop freezes as soon as the divisor is zero.
-/
namespace PlanarHgas.BitModel.DenseChain
open DenseRat DenseRat.Binary DenseRat.Elimination Subdivision Polynomial Remainder

abbrev State := (Coefs × Coefs) × ℤ × ℤ

def advance (s : State) : State :=
  let ((a,b),(z,d)) := s
  if lc b = 0 then s
  else ((b,DenseRat.rem a b),z+d*Sturm.ends a b,-d)

theorem advance_fp : FP advance := by
  have hp : FP (fun t : State => (t.1.2,DenseRat.rem t.1.1 t.1.2)) := FP.id.fst.snd.pair (rem_fp.comp FP.id.fst)
  have hu : FP (fun t : State => t.2.1+t.2.2*Sturm.ends t.1.1 t.1.2) := FP.id.snd.fst.iadd (FP.id.snd.snd.imul (ends_fp.comp FP.id.fst))
  apply (((lc_fp.comp FP.id.fst.snd).qeq (.const 0)).cond FP.id
    (hp.pair (hu.pair FP.id.snd.snd.ineg))).congr
  rintro ⟨⟨a,b⟩,z,d⟩
  simp [advance]

open private gcdAux from PlanarHgas.DenseDiv

theorem exact_run (j : ℕ) (a b : Coefs) (z d : ℤ) :
    let r := advance^[j] ((a,b),z,d)
    r.1.1 = gcdAux j b a ∧ r.2.1 = z + d*Sturm.run j a b := by
  induction j generalizing a b z d with
  | zero => simp [gcdAux,Sturm.run]
  | succ j ih =>
    by_cases hb : lc b = 0
    · have he : advance ((a,b),z,d) = ((a,b),z,d) := by simp [advance,hb]
      rw [Function.iterate_fixed he]
      simp [gcdAux,Sturm.run,hb]
    · rw [Function.iterate_succ_apply]
      simp only [advance,gcdAux,Sturm.run,hb,if_false]
      obtain ⟨h₁,h₂⟩ := ih b (DenseRat.rem a b) (z+d*Sturm.ends a b) (-d)
      refine ⟨h₁,h₂.trans ?_⟩
      ring

private theorem sign_bound (x : ℚ) : (Sturm.signQ x).natAbs ≤ 1 := by
  unfold Sturm.signQ
  split
  · decide
  · split <;> decide

private theorem ends_bound (a b : Coefs) : (Sturm.ends a b).natAbs ≤ 2 := by
  have h (x y : ℚ) : (Sturm.signQ x * Sturm.signQ y).natAbs ≤ 1 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (sign_bound x) (sign_bound y)
  unfold Sturm.ends
  rw [sub_eq_add_neg]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_neg]
  exact Nat.add_le_add (h _ _) (h _ _)

theorem invariant (a b : Coefs) (j : ℕ) :
    let r := advance^[j] ((a,b),0,1)
    (∃ k, RemChain a b k r.1.1 r.1.2) ∧ r.2.1.natAbs ≤ 2*j ∧ r.2.2.natAbs ≤ 1 := by
  induction j with
  | zero => exact ⟨⟨0,.start⟩,le_rfl,le_rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    generalize advance^[j] ((a,b),0,1) = r at *
    obtain ⟨⟨p,q⟩,z,d⟩ := r
    obtain ⟨⟨k,hc⟩,hz,hd⟩ := ih
    change RemChain a b k p q at hc
    change z.natAbs ≤ 2*j at hz
    change d.natAbs ≤ 1 at hd
    by_cases hq : lc q = 0
    · simp only [advance,hq,if_true]
      exact ⟨⟨k,hc⟩,by omega,hd⟩
    · simp only [advance,hq,if_false,Int.natAbs_neg]
      refine ⟨⟨k+1,hc.step hq (Or.inl rfl)⟩,(Int.natAbs_add_le _ _).trans ?_,hd⟩
      rw [Int.natAbs_mul,Nat.mul_succ]
      exact Nat.add_le_add hz (Nat.mul_le_mul hd (ends_bound p q))

/-- A polynomial majorant for the size of each list along the chain. -/
noncomputable def chainPoly (p : ℕ[X]) :=
  let l := (p+p)*p
  let h := (p+p+1+p+(p+l))*(p+p+1+p)
  p + (p+l+1+(p+C 2)*(h+1)+(l+1))

theorem eval_chainPoly (p : ℕ[X]) (m : ℕ) :
    (chainPoly p).eval m = p.eval m + remBits (p.eval m) (p.eval m) := by
  simp only [chainPoly,remBits,chainBits,stageBits,minorHeight,eval_add,eval_mul,eval_C,eval_one]

private theorem state_bound {a b : Coefs} {n j : ℕ}
    (ha : Box n a) (hb : Box n b) (hj : j ≤ n) :
    let r := advance^[j] ((a,b),0,1)
    let m := n + remBits n n
    (Box m r.1.1 ∧ Box m r.1.2) ∧ bits r.2 ≤ 2*n+5 := by
  obtain ⟨⟨k,hc⟩,hz,hd⟩ := invariant a b j
  obtain ⟨hu,hv⟩ := hc.length_le ha.len hb.len
  obtain ⟨hu',hv'⟩ := hc.bits ha.len hb.len ha.fit.mem hb.fit.mem
  have pos : 0 < n+remBits n n := (ha.fit 0).pos.trans_le (Nat.le_add_right ..)
  refine ⟨⟨⟨hu.trans (Nat.le_add_right ..),Fits.of_mem pos ?_⟩,
    ⟨hv.trans (Nat.le_add_right ..),Fits.of_mem pos ?_⟩⟩,?_⟩
  · exact fun y hy => (hu' y hy).mono (Nat.le_add_left ..)
  · exact fun y hy => (hv' y hy).mono (Nat.le_add_left ..)
  · have h (x : ℤ) : bits x ≤ x.natAbs+2 :=
      Nat.add_le_add_right (Nat.size_le.mpr Nat.lt_two_pow_self) _
    let r := advance^[j] ((a,b),0,1)
    change bits (r.2.1,r.2.2) ≤ _
    rw [bits_pair]
    exact (Nat.add_le_add (h _) (h _)).trans
      (by change r.2.1.natAbs ≤ _ at hz; change r.2.2.natAbs ≤ _ at hd; omega)

def run (t : Coefs × Coefs) := advance^[deg t.2+1] (t,0,1)

theorem run_fp : FP run := by
  let p : ℕ[X] := X+1
  let q := coefsCost (chainPoly p)
  have hl (x : Coefs × Coefs) : deg x.2+1 ≤ p.eval (bits x) := by
    obtain ⟨a,b⟩ := x
    simp only [p,bits_pair,eval_add,eval_X,eval_one]
    exact Nat.add_le_add_right (((deg_le_length b).trans (length_le b)).trans
      (Nat.le_add_left ..)) _
  refine FP.iterate ((deg_fp.comp FP.id.snd).nadd (.const 1))
    (FP.id.pair (.const (0,1))) (advance_fp.comp FP.id.snd) p
    (q+q+(C 2*p+C 5)) hl ?_
  rintro ⟨a,b⟩ j hj
  let n := p.eval (bits (a,b))
  have ha : Box n a := by simp only [n,p,eval_add,eval_X,eval_one]; exact coefs_box (Nat.le_add_right ..)
  have hb : Box n b := by simp only [n,p,eval_add,eval_X,eval_one]; exact coefs_box (Nat.le_add_left ..)
  obtain ⟨⟨hu,hv⟩,hs⟩ := state_bound ha hb (hj.trans (hl (a,b)))
  let r := advance^[j] ((a,b),0,1)
  change bits ((r.1.1,r.1.2),r.2) ≤ _
  rw [bits_pair,bits_pair,eval_add,eval_add,eval_add,eval_mul,eval_C,eval_C]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) hs
  · apply coefs_le
    rw [eval_chainPoly]
    exact hu
  · apply coefs_le
    rw [eval_chainPoly]
    exact hv

end PlanarHgas.BitModel.DenseChain
