import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.Tactic.Ring

/-! Reduction of integral roots and lifting the squaring map at a prime over two. -/

namespace PlanarHgas.Quintic

open NumberField

/-- At a prime above two, some Galois element acts on the residue field by squaring. -/
theorem exists_frob_two (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (Q : Ideal (𝓞 K)) (σ : Gal(K/ℚ)), Q.IsMaximal ∧ (2 : (𝓞 K) ⧸ Q) = 0 ∧
      ∀ x : 𝓞 K, Ideal.Quotient.mk Q (σ • x) = (Ideal.Quotient.mk Q x) ^ 2 := by
  let p := Ideal.span {((2 : ℕ) : ℤ)}
  haveI : p.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p
  have h2 : (2 : 𝓞 K) ∈ Q := by
    have hh := (Ideal.mem_of_liesOver Q p 2).mp (Ideal.subset_span (by simp))
    simpa using hh
  have hne : Q ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at h2
    exact two_ne_zero h2
  haveI : Finite ((𝓞 K) ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hne
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) Q
  refine ⟨Q, σ, hQ, ?_, fun x => ?_⟩
  · simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr h2)
  · have he := hσ.mk_apply x
    rw [← Ideal.over_def Q p, Int.card_ideal_quot] at he
    exact he

/-- Distinct roots have distinct reductions. Otherwise the divided difference would
reduce to zero at their common residue, forcing the derivative to vanish there.
In characteristic two the polynomial equals X times its derivative plus one. -/
theorem root_reduction_injective {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [Nontrivial S] (f : R →+* S) (h2 : (2 : S) = 0)
    {x y : R} (hx : x^5 - x + 1 = 0) (hy : y^5 - y + 1 = 0)
    (he : f x = f y) : x = y := by
  by_contra hne
  have h : (x - y) * (x^4 + x^3*y + x^2*y^2 + x*y^3 + y^4 - 1) = 0 := by
    calc
      _ = (x^5 - x + 1) - (y^5 - y + 1) := by ring
      _ = 0 := by rw [hx, hy, sub_zero]
  have hq := congrArg f ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
  have hr := congrArg f hy
  simp only [map_add, map_sub, map_mul, map_one, map_pow, map_zero, he] at hq hr
  apply one_ne_zero (α := S)
  calc
    1 = (f y ^ 5 - f y + 1) - f y *
        (f y ^ 4 + f y ^ 3 * f y + f y ^ 2 * f y ^ 2 + f y * f y ^ 3 + f y ^ 4 - 1)
        + 2 * (2 * f y ^ 5) := by ring
    _ = 0 := by rw [hq, hr, h2]; simp

/-- The quadratic and cubic factors modulo two give periods dividing two
and three respectively. Neither has a fixed point. -/
theorem root_periods {S : Type*} [CommRing S] [IsDomain S] (h2 : (2 : S) = 0)
    {x : S} (hx : x^5 - x + 1 = 0) : x^2 ≠ x ∧ (x^4 = x ∨ x^8 = x) := by
  constructor
  · intro he
    have h : x^5 - x + 1 = (x^2 - x) * (x^3 + x^2 + x + 1) + 1 := by ring
    rw [hx, he, sub_self, zero_mul, zero_add] at h
    exact zero_ne_one h
  have hf : (x^2 + x + 1) * (x^3 + x^2 + 1) = 0 := by
    calc
      _ = (x^5 - x + 1) + 2 * (x^4 + x^3 + x^2 + x) := by ring
      _ = 0 := by rw [hx, h2, zero_mul, zero_add]
  rcases mul_eq_zero.mp hf with h | h
  · left
    apply sub_eq_zero.mp
    calc
      x^4 - x = (x^2 + x + 1) * (x^2 - x) := by ring
      _ = 0 := by rw [h, zero_mul]
  · right
    apply sub_eq_zero.mp
    calc
      x^8 - x = (x^3 + x^2 + 1) * (x^5 + x^4 + x^3 + x)
          - 2 * (x^7 + x^6 + x^5 + x^4 + x^3 + x) := by ring
      _ = 0 := by rw [h, h2, zero_mul, zero_mul, sub_zero]

end PlanarHgas.Quintic
