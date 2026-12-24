import PlanarHgas.QEScalar

/-! Polynomial families of bounded degree with piecewise rational coefficients. -/
namespace PlanarHgas.QE
open Polynomial Sturm
noncomputable section
variable {A ι : Type} {R : Subring (A → ℝ)}

theorem Regular.sum (s : Finset ι) (f : ι → A → ℝ) (h : ∀ i, Regular R (f i)) :
    Regular R (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Regular.zero R
  | insert x s hx ih => simpa only [Finset.sum_insert hx] using (h x).add ih

theorem Disc.finset_all (s : Finset ι) {p : A → ι → Prop} (h : ∀ i, Disc R (fun a => p a i)) :
    Disc R (fun a => ∀ i ∈ s, p a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Disc.const R True
  | insert x s hx ih => simpa only [Finset.forall_mem_insert] using (h x).zip ih And

theorem Disc.all [Finite ι] {p : A → ι → Prop} (h : ∀ i, Disc R (fun a => p a i)) :
    Disc R (fun a => ∀ i, p a i) := by
  letI := Fintype.ofFinite ι
  simpa using Disc.finset_all Finset.univ h

structure Family (R : Subring (A → ℝ)) (p : A → ℝ[X]) : Prop where
  bound : ∃ n, ∀ a, (p a).natDegree ≤ n
  coeff : ∀ i, Regular R (fun a => (p a).coeff i)

namespace Family
variable {p q : A → ℝ[X]}

theorem congr (hp : Family R p) {q : A → ℝ[X]} (h : ∀ a, p a = q a) : Family R q :=
  funext h ▸ hp

theorem constant {c : A → ℝ} (hc : Regular R c) : Family R (fun a => C (c a)) := by
  refine ⟨⟨0,by simp⟩,fun i => ?_⟩
  by_cases h : i = 0
  · simpa [h] using hc
  · simpa [coeff_C,h,Ne.symm h] using Regular.zero R

theorem zero (R : Subring (A → ℝ)) : Family R (fun _ => 0) := by
  simpa using constant (Regular.zero R)

theorem one (R : Subring (A → ℝ)) : Family R (fun _ => 1) := by
  simpa using constant (Regular.one R)

theorem Xpow (R : Subring (A → ℝ)) (k : ℕ) : Family R (fun _ => X^k) := by
  refine ⟨⟨k,by simp⟩,fun i => ?_⟩
  by_cases h : k = i
  · simpa [coeff_X_pow,h] using Regular.one R
  · simpa [coeff_X_pow,h,Ne.symm h] using Regular.zero R

theorem add (hp : Family R p) (hq : Family R q) : Family R (fun a => p a + q a) := by
  obtain ⟨n,hn⟩ := hp.bound
  obtain ⟨m,hm⟩ := hq.bound
  refine ⟨⟨max n m,fun a => natDegree_add_le _ _ |>.trans (max_le_max (hn a) (hm a))⟩,fun i => ?_⟩
  simpa using (hp.coeff i).add (hq.coeff i)

theorem neg (hp : Family R p) : Family R (fun a => -p a) :=
  ⟨by simpa using hp.bound, fun i => by simpa using (hp.coeff i).neg⟩

theorem sub (hp : Family R p) (hq : Family R q) : Family R (fun a => p a - q a) :=
  (hp.add hq.neg).congr (fun _ => (sub_eq_add_neg ..).symm)

theorem mul (hp : Family R p) (hq : Family R q) : Family R (fun a => p a * q a) := by
  obtain ⟨n,hn⟩ := hp.bound
  obtain ⟨m,hm⟩ := hq.bound
  refine ⟨⟨n + m,fun a => natDegree_mul_le.trans (Nat.add_le_add (hn a) (hm a))⟩,fun i => ?_⟩
  simp only [coeff_mul]
  exact Regular.sum (Finset.antidiagonal i) (fun j a => (p a).coeff j.1 * (q a).coeff j.2)
    (fun j => (hp.coeff j.1).mul (hq.coeff j.2))

theorem deriv (hp : Family R p) : Family R (fun a => derivative (p a)) := by
  obtain ⟨n,hn⟩ := hp.bound
  refine ⟨⟨n,fun a => (natDegree_derivative_le _).trans
    ((Nat.sub_le _ _).trans (hn a))⟩,fun i => ?_⟩
  simp only [coeff_derivative]
  exact (hp.coeff (i+1)).mul ((Regular.natCast _ i).add (.one _))

end Family
end
end PlanarHgas.QE
