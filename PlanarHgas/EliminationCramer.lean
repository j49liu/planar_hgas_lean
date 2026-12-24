import PlanarHgas.FactorHeightCramer
import PlanarHgas.RatSize

/-!
# Heights for rectangular rational systems

Clear each row independently, including its right-hand side. Cramer's
rule on an independent subsystem then bounds the reduced numerator and
denominator of every solution coordinate.
-/

namespace PlanarHgas.DenseRat.Elimination
open Subdivision Finset

variable {n m b k : ℕ}

private theorem clear_entry {r : ℚ} {d : ℕ} (hr : Sized b r) (hd : d ≤ 2^k)
    (h : r.den ∣ d) :
    ∃ z : ℤ, |z| ≤ (2 : ℤ)^(b+k) ∧ (z : ℚ) = d * r := by
  refine ⟨r.num * (d / r.den : ℕ),?_,?_⟩
  · rw [abs_mul,Int.abs_natCast,← Int.natCast_natAbs,pow_add]
    exact mul_le_mul (by exact_mod_cast (Nat.size_le.mp hr.1).le)
      (by exact_mod_cast (Nat.div_le_self _ _).trans hd) (by positivity) (by positivity)
  · rw [Int.cast_mul,Int.cast_natCast]
    have he : (r.num : ℚ) = r * r.den :=
      (div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)).mp (Rat.num_div_den r)
    rw [he,mul_assoc,← Nat.cast_mul,Nat.mul_div_cancel' h,mul_comm]

private theorem clear_row (u : Fin m → ℚ) (y : ℚ) (hu : ∀ i, Sized b (u i))
    (hy : Sized b y) :
    ∃ (d : ℕ) (a : Fin m → ℤ) (c : ℤ), 0 < d ∧
      (∀ i, |a i| ≤ (2 : ℤ)^(b+(m+1)*b)) ∧ |c| ≤ (2 : ℤ)^(b+(m+1)*b) ∧
      (∀ i, (a i : ℚ) = d * u i) ∧ (c : ℚ) = d * y := by
  let d := y.den * ∏ i, (u i).den
  have hd : d ≤ 2^((m+1)*b) := by
    unfold d
    rw [Nat.succ_mul,pow_add,mul_comm]
    refine Nat.mul_le_mul ?_ (Nat.size_le.mp hy.2).le
    have h := prod_le_prod' (s := univ) (fun i _ => (Nat.size_le.mp (hu i).2).le)
    simpa [pow_mul'] using h
  obtain ⟨c,hc,he⟩ := clear_entry hy hd (dvd_mul_right _ _)
  choose a ha ha' using fun i =>
    clear_entry (hu i) hd (dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ i)) _)
  exact ⟨d,a,c,Nat.mul_pos y.den_pos (prod_pos fun _ _ => Rat.den_pos _),ha,hc,ha',he⟩

def solutionBits (m b : ℕ) := (m + (b+(m+1)*b))*m + 1

theorem solutionBits_mono {u v : ℕ} (hm : m ≤ n) (hb : u ≤ v) :
    solutionBits m u ≤ solutionBits n v := by
  unfold solutionBits
  gcongr

private theorem size_of_abs {z : ℤ} (hz : |z| ≤ (2:ℤ)^k) : z.natAbs.size ≤ k+1 := by
  rw [← Int.natCast_natAbs] at hz
  exact (Nat.size_le_size (show z.natAbs ≤ 2^k by exact_mod_cast hz)).trans_eq Nat.size_pow

/-- An arbitrary collection of rows indexed by the natural numbers.
Only the column count enters the exponent. -/
theorem system_sized (u : ℕ → Fin m → ℚ) (y : ℕ → ℚ) (x : Fin m → ℚ)
    (hu : ∀ i j, Sized b (u i j)) (hy : ∀ i, Sized b (y i))
    (hx : ∀ i, ∑ j, u i j * x j = y i)
    (hk : ∀ v : Fin m → ℚ, (∀ i, ∑ j, u i j * v j = 0) → v = 0) :
    ∀ j, Sized (solutionBits m b) (x j) := by
  choose d a c hd ha hc he he' using fun i => clear_row (u i) (y i) (hu i) (hy i)
  have row (v : Fin m → ℚ) (i : ℕ) :
      ∑ j, (a i j : ℚ) * v j = d i * ∑ j, u i j * v j := by
    simp_rw [he,mul_assoc,mul_sum]
  have hsol (i : ℕ) : ∑ j, (a i j : ℚ) * x j = (c i : ℚ) := by rw [row,hx,he']
  have hker (v : Fin m → ℚ) (h : ∀ i, ∑ j, (a i j : ℚ) * v j = 0) : v = 0 := by
    apply hk
    intro i
    specialize h i
    rw [row] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (hd i).ne')
  obtain ⟨D,N,hD,hD',hN,hNx⟩ := FactorHeight.system_bits a c x ha hc hsol hker
  intro j
  have heq : x j = (N j : ℚ) / D := by
    apply (eq_div_iff (by exact_mod_cast hD : (D : ℚ) ≠ 0)).mpr
    rw [mul_comm,hNx]
  rw [heq]
  simpa only [solutionBits,Fintype.card_fin] using
    Sized.of_frac hD (size_of_abs (hN j)) (size_of_abs hD')

def sumBits (m b k : ℕ) := 1 + (b+k+1)*m

theorem sum_sized (u v : Fin m → ℚ) (hu : ∀ i, Sized b (u i)) (hv : ∀ i, Sized k (v i)) :
    Sized (sumBits m b k) (∑ i, u i * v i) := by
  have ht (s : Finset (Fin m)) : Sized (sumBits s.card b k) (∑ i ∈ s, u i * v i) := by
    induction s using Finset.induction_on with
    | empty => simpa [sumBits] using Sized.zero
    | @insert i s hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi]
      exact (((hu i).mul (hv i)).add ih).mono (by unfold sumBits; rw [Nat.mul_succ]; omega)
  simpa using ht univ

end PlanarHgas.DenseRat.Elimination
