import PlanarHgas.SturmIndex

/-! The Sturm–Tarski query on the whole line. The reduced logarithmic
derivative has a simple pole at a root a precisely when the weight
is nonzero at a. Multiplicity changes the residue by a positive factor,
so every distinct real root is counted once. -/

namespace PlanarHgas.Sturm
open Polynomial

noncomputable section
variable {p q g f w : ℝ[X]} {x : ℝ}

private theorem cancel_at_root (hf : f ≠ 0) (hx : f.eval x = 0)
    (he : p * (f.derivative * w) = f*q) :
    ∃ (k : ℕ) (u v : ℝ[X]), u.eval x ≠ 0 ∧ v.eval x = (k+1 : ℝ)*u.eval x ∧
      p * (v*w) = (X-C x) * (u*q) := by
  obtain ⟨u,hu,hn⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf x
  have hpos := (rootMultiplicity_pos hf (x := x)).mpr hx
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk] at hu
  let v := C ((k:ℝ)+1)*u + (X-C x)*u.derivative
  refine ⟨k,u,v,mt dvd_iff_isRoot.mpr hn,by simp [v],?_⟩
  have hv : f.derivative = (X-C x)^k * v := by
    rw [hu,derivative_mul,derivative_pow,derivative_X_sub_C, Nat.succ_sub_one,
      Nat.cast_succ,pow_succ]
    unfold v
    ring
  rw [hv,hu,pow_succ] at he
  apply mul_left_cancel₀ (pow_ne_zero k (X_sub_C_ne_zero x))
  calc
    _ = p * ((X-C x)^k * v * w) := by ring
    _ = _ := he.trans (by ring)

private theorem reduced_root (hf : f ≠ 0) (hx : f.eval x = 0) (hc : IsCoprime p q)
    (he : p * (f.derivative * w) = f*q) :
    (p.eval x = 0 ↔ w.eval x ≠ 0) ∧
      (p.eval x = 0 → jump p x * sgn (q.eval x) = 2 * sgn (w.eval x)) := by
  obtain ⟨k,u,v,hu,hv,h⟩ := cancel_at_root hf hx he
  have hk : 0 < (k:ℝ)+1 := by positivity
  have h₁ := congrArg (Polynomial.eval x) h
  simp only [eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,hv] at h₁
  have h₂ (hp : p.eval x = 0) :
      p.derivative.eval x * ((k:ℝ)+1) * w.eval x = q.eval x := by
    have hd := congrArg (fun t : ℝ[X] => t.derivative.eval x) h
    simp only [derivative_mul,derivative_X_sub_C,eval_add,eval_mul,eval_sub,eval_X,eval_C,
      sub_self,zero_mul,one_mul,hp,add_zero,hv] at hd
    apply mul_left_cancel₀ hu
    convert hd using 1
    ring
  have h₃ (hp : p.eval x = 0) : w.eval x ≠ 0 := by
    intro hw
    apply no_common hc hp
    rw [← h₂ hp,hw,mul_zero]
  refine ⟨⟨h₃, fun hw => (mul_eq_zero.mp h₁).resolve_right
    (mul_ne_zero (mul_ne_zero hk.ne' hu) hw)⟩,fun hp => ?_⟩
  have hd : p.derivative.eval x ≠ 0 := by
    intro hz
    apply no_common hc hp
    rw [← h₂ hp,hz,zero_mul,zero_mul]
  rw [jump_simple hp hd, ← h₂ hp, sgn_mul, sgn_mul, sgn_pos hk, mul_one,
    mul_assoc, ← mul_assoc (sgn _), ← sgn_mul, sgn_pos (mul_self_pos.mpr hd), one_mul]

theorem tarski (hf : f ≠ 0) (w : ℝ[X]) :
    loop ((f.derivative*w).natDegree+1) f (f.derivative*w) =
      2 * ∑ x ∈ f.roots.toFinset, sgn (w.eval x) := by
  letI := EuclideanDomain.gcdMonoid ℝ[X]
  let g := gcd (f.derivative*w) f
  let p := f/g
  let q := (f.derivative*w)/g
  have hg : g ≠ 0 := by
    intro h
    have hdiv : g ∣ f := gcd_dvd_right _ _
    rw [h,zero_dvd_iff] at hdiv
    exact hf hdiv
  have hp : g*p = f := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  have hq : g*q = f.derivative*w := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hc : IsCoprime p q := (isCoprime_div_gcd_div_gcd (p := f.derivative*w) hf).symm
  have hn : p ≠ 0 := right_ne_zero_of_mul (hp.symm ▸ hf : g*p ≠ 0)
  have he : p * (f.derivative*w) = f*q := by rw [← hq, ← hp]; ring
  have hl := loop_correct (k := (f.derivative*w).natDegree+1) hg hn hc (by rw [hq]; omega)
  rw [hq,hp] at hl
  rw [hl,index,Finset.mul_sum]
  have hsub : p.roots.toFinset ⊆ f.roots.toFinset := by
    intro x hx
    have hroot : p.eval x = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    rw [Multiset.mem_toFinset,mem_roots hf,IsRoot.def,← hp,eval_mul,hroot,mul_zero]
  refine (Finset.sum_congr (s₂ := p.roots.toFinset) rfl
    (g := fun x => 2 * sgn (w.eval x)) ?_).trans (Finset.sum_subset hsub ?_)
  · intro x hx
    exact (reduced_root hf (x := x)
      (isRoot_of_mem_roots (Multiset.mem_toFinset.mp (hsub hx))) hc he).2
        (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))
  · intro x hx hpx
    have hx' : f.eval x = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    have hw : w.eval x = 0 := by
      by_contra h
      exact hpx (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr
        ((reduced_root hf hx' hc he).1.mpr h)))
    rw [hw,sgn_zero,mul_zero]

end
end PlanarHgas.Sturm
