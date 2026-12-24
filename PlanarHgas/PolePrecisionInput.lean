import PlanarHgas.PolePrecisionBounds

/-! Explicit precision sufficient to recover a residue label from a
Gaussian rational approximation of a pole. -/

namespace PlanarHgas.PolePrecision
open Polynomial Newton
open scoped ComplexConjugate

variable {n u τ τ₁ : ℕ} {z w : ℂ} {P A D : ℤ[X]}

private theorem deriv_coeff (hp : P.natDegree ≤ n)
    (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ)^u) (i : ℕ) :
    |P.derivative.coeff i| ≤ (2 : ℤ)^(u+n) := by
  rw [coeff_derivative]
  by_cases hi : i+1 ≤ n
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i:ℤ)+1), pow_add]
    exact mul_le_mul (hc _) (by exact_mod_cast hi.trans Nat.lt_two_pow_self.le)
      (by positivity) (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hi)), zero_mul, abs_zero]
    positivity

private theorem eval_size (hp : P.natDegree ≤ n)
    (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ)^u) (hz : ‖z‖ ≤ 2 + (2 : ℝ)^τ) :
    ‖(P.map (algebraMap ℤ ℂ)).eval z‖ ≤ (2 : ℝ)^(n+u+(τ+2)*n) := by
  have ht : ‖z‖ ≤ (2 : ℝ)^(τ+2) := by linarith only [hz,size_bound τ]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_map_le).trans hp))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), (2 : ℝ)^u * (2^(τ+2))^n := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul (coeff_size hc i) ((pow_le_pow_left₀ (norm_nonneg _) ht _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        pow_add _ (n+u), pow_add _ n, pow_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))) (by positivity)

/-- An exponent b such that M = 2ᵇ bounds the numerator and the two
derivatives on the disk. -/
def diskBits (n τ τ₁ : ℕ) := n+(τ+τ₁+2*n)+(τ+2)*n

theorem disk_bound (hg : A.natDegree ≤ D.natDegree)
    (hd : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) (ha : ∀ i, |A.coeff i| ≤ (2 : ℤ)^τ₁)
    (t : ℂ) (ht : ‖t‖ ≤ 2 + (2 : ℝ)^τ) :
    let M := (2 : ℝ)^diskBits D.natDegree τ τ₁
    ‖(A.map (algebraMap ℤ ℂ)).eval t‖ ≤ M ∧
    ‖(A.map (algebraMap ℤ ℂ)).derivative.eval t‖ ≤ M ∧
    ‖(D.map (algebraMap ℤ ℂ)).derivative.derivative.eval t‖ ≤ M := by
  have hA := (natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hg)
  have hD := (natDegree_derivative_le D).trans (Nat.sub_le _ _)
  have hD' := (natDegree_derivative_le D.derivative).trans ((Nat.sub_le _ _).trans hD)
  dsimp only [diskBits]
  simp only [derivative_map]
  refine ⟨(eval_size hg ha ht).trans ?_, (eval_size hA (deriv_coeff hg ha) ht).trans ?_,
    (eval_size hD' (deriv_coeff hD (deriv_coeff le_rfl hd)) ht).trans ?_⟩ <;>
    exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The pole estimates before the choice of the approximation. -/
theorem pole_bounds (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hd : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ)
    (hz : z ∈ poles D) (hi : z.im ≠ 0) :
    let σ := sigma0 D.natDegree τ
    ‖z‖ ≤ 1 + (2 : ℝ)^τ ∧ 1/(2 : ℝ)^(σ+1) ≤ |z.im| ∧
      1/(2 : ℝ)^(σ*(D.natDegree-1)) ≤ ‖(D.map (algebraMap ℤ ℂ)).derivative.eval z‖ := by
  intro σ
  have hinj : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  have hn := (Polynomial.map_ne_zero_iff hinj).mp hs.ne_zero
  have hl : 1 ≤ ‖(D.map (algebraMap ℤ ℂ)).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective hinj]
    change 1 ≤ ‖(D.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hn)
  have hr := Multiset.mem_toFinset.mp hz
  have hsep := root_separation hs hd z hz
  refine ⟨root_size hs.ne_zero hl (coeff_size hd) hr, ?_, ?_⟩
  · have h := hsep _ (poles_conj hn hz) (fun e => hi (Complex.conj_eq_iff_im.mp e.symm))
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    change 1 / (2 : ℝ)^σ < _ at h
    rw [pow_succ]
    field_simp at h ⊢
    linarith
  · rw [derivative_at_root hs hr, norm_mul, norm_prod]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hl)
    have hcard := Finset.card_erase_of_mem hz
    rw [poles_card hs] at hcard
    rw [pow_mul, ← one_pow (D.natDegree-1) (M := ℝ), ← div_pow, ← hcard, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun w hw => ?_
    exact (hsep _ (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1.symm).le

/-- A uniform number of bits for all poles of D. Here s is the
separation exponent of the polynomial for the imaginary parts. -/
def poleBits (n τ τ₁ s : ℕ) :=
  let σ := sigma0 n τ
  σ + s + 2 * (σ * (n-1)) + 2 * diskBits n τ τ₁ + 5

/-- In terms of degrees and bit sizes of D, A and the supplied polynomial
for imaginary parts, this precision is polynomially bounded. -/
theorem poleBits_bound (n τ τ₁ m v : ℕ) :
    poleBits n τ τ₁ (sigma0 m v) ≤
      n * (τ + 2*n) + m * (v + 2*m) + 2 * (n * (τ + 2*n) * n) +
      2 * diskBits n τ τ₁ + 5 := by
  have hs (k t : ℕ) : sigma0 k t ≤ k * (t + 2*k) := by
    have h : Nat.clog 2 (k+1) ≤ k := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    exact Nat.mul_le_mul_left _ (by omega)
  dsimp only [poleBits]
  gcongr <;> first | apply hs | omega

/-- Given the square-free polynomial P for the imaginary parts, every
Gaussian rational approximation within the specified error yields the
isolating interval of Section 7. We use the same separation exponent
even for a linear P, where any positive separation bound works. -/
theorem label_of_approx {v : ℕ} (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hg : A.natDegree ≤ D.natDegree)
    (hd : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) (ha : ∀ i, |A.coeff i| ≤ (2 : ℤ)^τ₁)
    (hz : z ∈ poles D) (hi : z.im ≠ 0)
    (hP : (P.map (algebraMap ℤ ℂ)).Separable)
    (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ)^v)
    (hr : (P.map (algebraMap ℤ ℝ)).eval (residue A D z).im = 0)
    (hw : RationalPair w)
    (he : ‖w-z‖ < 1/(2 : ℝ)^poleBits D.natDegree τ τ₁ (sigma0 P.natDegree v)) :
    let η := 1 / (2 : ℚ)^sigma0 P.natDegree v
    (0 < w.im ↔ 0 < z.im) ∧ ∃ c : ℚ, (residue A D w).im = c ∧
      (RootLabel.mk P (c-η/2) (c+η/2)).represents (residue A D z).im := by
  intro η
  let σ := sigma0 D.natDegree τ
  let d := σ * (D.natDegree - 1)
  let b := diskBits D.natDegree τ τ₁
  have hm : 1 ≤ (2 : ℝ)^b := one_le_pow₀ (by norm_num)
  have hδ : 1/(2 : ℝ)^d ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have ht := dyadic_threshold σ d (sigma0 P.natDegree v) b hm le_rfl
  obtain ⟨hsz,him,hder⟩ := pole_bounds hs hd hz hi
  obtain ⟨hpos,_,_,herror,hlt⟩ :=
    estimate hm (by positivity) hδ hsz him hder (disk_bound hg hd ha) ht he
  obtain ⟨c,hc'⟩ := beta_rat A D hw
  rw [hc'] at herror
  exact ⟨hpos,c,hc',represents_of_separable hP hc hr (herror.trans_lt hlt)⟩

end PlanarHgas.PolePrecision
