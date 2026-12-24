import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.NumberField.Basic

/-! A finite trace test for a rational linear relation. For each summand
x, interpolate conjugation on its distinct complex conjugates. Testing
the powers of x against the proposed sum then tests the conjugate of x
against that sum in every embedding, after summing over embeddings. -/
namespace PlanarHgas.TraceTest
open Polynomial
open scoped Classical ComplexConjugate

variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

private theorem trace_moment {x y : K} {k : ℕ} (h : Algebra.trace ℚ K (y*x^k) = 0) :
    ∑ σ : K →ₐ[ℚ] ℂ, σ y * σ x ^ k = 0 := by
  simpa only [map_mul,map_pow,h,map_zero] using
    (trace_eq_sum_embeddings ℂ (K := ℚ) (x := y*x^k)).symm

private theorem trace_polynomial {x y : K} {n : ℕ}
    (h : ∀ k < n, Algebra.trace ℚ K (y*x^k) = 0)
    {p : ℂ[X]} (hp : p.degree < n) :
    ∑ σ : K →ₐ[ℚ] ℂ, σ y * p.eval (σ x) = 0 := by
  by_cases hz : p = 0
  · simp [hz]
  have hl := (natDegree_lt_iff_degree_lt hz).mpr hp
  simp_rw [eval_eq_sum_range' hl,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  have he := trace_moment (h k (Finset.mem_range.mp hk))
  simp_rw [mul_left_comm _ (p.coeff k)]
  rw [← Finset.mul_sum,he,mul_zero]

theorem trace_conjugate {x y : K}
    (h : ∀ k < (minpoly ℚ x).natDegree, Algebra.trace ℚ K (y*x^k) = 0) :
    ∑ σ : K →ₐ[ℚ] ℂ, σ y * conj (σ x) = 0 := by
  let p := (minpoly ℚ x).map (algebraMap ℚ ℂ)
  let s := p.roots.toFinset
  have hinj : Set.InjOn (id : ℂ → ℂ) s := Function.injective_id.injOn
  have hs : s.card ≤ (minpoly ℚ x).natDegree :=
    (Multiset.toFinset_card_le _).trans ((card_roots' (p := p)).trans natDegree_map_le)
  have hm (σ : K →ₐ[ℚ] ℂ) : σ x ∈ s := by
    have hp : p ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero (IsIntegral.of_finite ℚ x))
    rw [show s = p.roots.toFinset from rfl,Multiset.mem_toFinset,mem_roots hp,IsRoot.def]
    unfold p
    rw [eval_map_algebraMap,aeval_algHom_apply,minpoly.aeval,map_zero]
  let q := Lagrange.interpolate s id (starRingEnd ℂ)
  have hd : q.degree < (minpoly ℚ x).natDegree :=
    (Lagrange.degree_interpolate_lt _ hinj).trans_le (by exact_mod_cast hs)
  have he (σ : K →ₐ[ℚ] ℂ) : q.eval (σ x) = conj (σ x) :=
    Lagrange.eval_interpolate_at_node _ hinj (hm σ)
  simpa only [he] using trace_polynomial h hd

variable {ι : Type*} [Fintype ι]

private theorem sum_norms {y : K}
    (h : ∑ σ : K →ₐ[ℚ] ℂ, σ y * conj (σ y) = 0) : y = 0 := by
  have ht := congrArg Complex.re h
  simp only [Complex.re_sum,Complex.mul_conj,Complex.ofReal_re,Complex.zero_re] at ht
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun σ _ => Complex.normSq_nonneg (σ y))).mp ht
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact (map_eq_zero_iff σ σ.injective).mp
    (Complex.normSq_eq_zero.mp (hall σ (Finset.mem_univ _)))

theorem trace_criterion (x : ι → K) (c : ι → ℚ) :
    let y := ∑ i, c i • x i
    y = 0 ↔ ∀ i, ∀ k < (minpoly ℚ (x i)).natDegree, Algebra.trace ℚ K (y * x i ^ k) = 0 := by
  intro y
  refine ⟨fun hy i k _ => by rw [hy,zero_mul,map_zero],fun h => ?_⟩
  have he (σ : K →ₐ[ℚ] ℂ) : conj (σ y) = ∑ i, (c i : ℂ) * conj (σ (x i)) := by
    simp only [y,map_sum,map_smul,Rat.smul_def,map_mul,map_ratCast]
  apply sum_norms
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp_rw [mul_left_comm _ (c i : ℂ)]
  rw [← Finset.mul_sum,trace_conjugate (h i),mul_zero]

/-- The normalized trace depends on a single minimal polynomial. -/
noncomputable def mean (p : ℚ[X]) : ℚ := -p.nextCoeff / p.natDegree

theorem trace_mean (x : K) :
    Algebra.trace ℚ K x = (Module.finrank ℚ K : ℚ) * mean (minpoly ℚ x) := by
  have hi := IsIntegral.of_finite ℚ x
  rw [trace_eq_finrank_mul_minpoly_nextCoeff,mean,← IntermediateField.adjoin.finrank hi,
    ← Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set K)) K,Nat.cast_mul]
  have he : (Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set K)) : ℚ) ≠ 0 :=
    by exact_mod_cast (Module.finrank_pos (R := ℚ)
      (M := ↥(IntermediateField.adjoin ℚ ({x} : Set K)))).ne'
  field_simp

/-- Every term of the test uses a product of two input numbers and
the degree and next coefficient of its minimal polynomial. Any upper
bound on the individual degree suffices for the row count. -/
theorem mean_criterion (x : ι → K) (c : ι → ℚ) (n : ι → ℕ)
    (hn : ∀ i, (minpoly ℚ (x i)).natDegree ≤ n i) :
    (∑ i, c i • x i) = 0 ↔
      ∀ i, ∀ k < n i, ∑ j, c j * mean (minpoly ℚ (x j * x i ^ k)) = 0 := by
  have ht (i : ι) (k : ℕ) :
      Algebra.trace ℚ K ((∑ j, c j • x j) * x i ^ k) = 0 ↔
      ∑ j, c j * mean (minpoly ℚ (x j * x i ^ k)) = 0 := by
    have he : Algebra.trace ℚ K ((∑ j, c j • x j) * x i ^ k) =
        (Module.finrank ℚ K : ℚ) * ∑ j, c j * mean (minpoly ℚ (x j * x i ^ k)) := by
      rw [Finset.sum_mul,map_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc,map_smul,smul_eq_mul,trace_mean,mul_left_comm]
    rw [he,mul_eq_zero,or_iff_right (Nat.cast_ne_zero.mpr
      (Module.finrank_pos (R := ℚ) (M := K)).ne')]
  constructor
  · exact fun hy i k _ => (ht i k).mp (by rw [hy,zero_mul,map_zero])
  · exact fun h => (trace_criterion x c).mpr
      (fun i k hk => (ht i k).mpr (h i k (hk.trans_le (hn i))))

theorem algebraic_criterion (x : ι → ℝ) (c : ι → ℚ) (n : ι → ℕ)
    (hx : ∀ i, IsAlgebraic ℚ (x i))
    (hn : ∀ i, (minpoly ℚ (x i)).natDegree ≤ n i) :
    (∑ i, (c i : ℝ) * x i) = 0 ↔
      ∀ i, ∀ k < n i, ∑ j, c j * mean (minpoly ℚ (x j * x i ^ k)) = 0 := by
  let F := IntermediateField.adjoin ℚ (Set.range x)
  haveI : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨i,rfl⟩
      exact (hx i).isIntegral)
  let y : ι → F := fun i => ⟨x i,IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hy (i : ι) : F.val (y i) = x i := rfl
  have hp (w : F) : minpoly ℚ (F.val w) = minpoly ℚ w := minpoly.algHom_eq F.val F.val.injective w
  have hd (i : ι) : (minpoly ℚ (y i)).natDegree ≤ n i := by rw [← hp (y i),hy]; exact hn i
  have h := mean_criterion y c n hd
  rw [← map_eq_zero_iff F.val F.val.injective, map_sum] at h
  simpa only [← hp,map_smul,map_mul,map_pow,map_ratCast,hy,Rat.smul_def] using h

end PlanarHgas.TraceTest
