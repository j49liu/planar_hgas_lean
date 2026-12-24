import PlanarHgas.AlgKernelHeight
import PlanarHgas.ResidueHeight
import PlanarHgas.RatSize

/-!
# Bit bounds for selected disks and the monic square-free polynomial

Each bisection introduces at most two factors of two in a common denominator
of the endpoints. Both endpoints remain bounded by the larger original
absolute value, including when a midpoint is itself a root.
-/

namespace PlanarHgas.DenseRat.Height

open Polynomial Subdivision FactorHeight

variable {x y : ℚ} {d k n : ℕ} {a : List ℤ}

theorem Small.of_num (hx : |x.num| ≤ (2 : ℤ)^k) (hd : x.den ≤ 2^k) : Small k x := by
  refine ⟨?_, hd⟩
  have h : |(x.num : ℚ)| ≤ (2 : ℚ)^k := by exact_mod_cast hx
  have he := congrArg abs (Rat.num_div_den x)
  rw [abs_div, Nat.abs_cast] at he
  rw [← he]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast x.den_pos)).trans h

theorem Small.of_sized (h : Sized k x) : Small k x := by
  apply Small.of_num _ (Nat.size_le.mp h.2).le
  rw [← Int.natCast_natAbs]
  exact_mod_cast (Nat.size_le.mp h.1).le

private def Endpoint (d k : ℕ) (x : ℚ) := x.den ∣ d ∧ |x| ≤ 2^k

private theorem Endpoint.twice (h : Endpoint d k x) : Endpoint (d*2) k x :=
  ⟨dvd_mul_of_dvd_left h.1 _, h.2⟩

private theorem Endpoint.mid (hx : Endpoint d k x) (hy : Endpoint d k y) :
    Endpoint (d*2) k ((x + y) / 2) := by
  constructor
  · rw [div_eq_mul_inv]
    exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul ((Rat.add_den_dvd_lcm _ _).trans
      (Nat.lcm_dvd hx.1 hy.1)) (by norm_num))
  · rw [abs_div, abs_of_pos (by norm_num : (0:ℚ) < 2), div_le_iff₀ (by norm_num), mul_two]
    exact (abs_add_le x y).trans (add_le_add hx.2 hy.2)

private theorem halve (a : List ℤ) (hx : Endpoint d k x) (hy : Endpoint d k y) :
    Endpoint (d*2*2) k (halveLabel a x y).1 ∧ Endpoint (d*2*2) k (halveLabel a x y).2 := by
  have hm := hx.mid hy
  unfold halveLabel
  dsimp only
  split
  · exact ⟨hx.twice.mid hm, hm.mid hy.twice⟩
  · split
    · exact ⟨hx.twice.twice, hm.twice⟩
    · exact ⟨hm.twice, hy.twice.twice⟩

theorem bisect (a : List ℤ) (hx : Small k x) (hy : Small k y) (n : ℕ) :
    Small (k+k+2*n) (bisectLabel a x y n).1 ∧ Small (k+k+2*n) (bisectLabel a x y n).2 := by
  suffices ∃ d : ℕ, 0 < d ∧ d ≤ 2^(k+k+2*n) ∧
      Endpoint d k (bisectLabel a x y n).1 ∧ Endpoint d k (bisectLabel a x y n).2 by
    obtain ⟨d, hd, hle, hu, hv⟩ := this
    have hm : (2:ℚ)^k ≤ 2^(k+k+2*n) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ⟨⟨hu.2.trans hm, (Nat.le_of_dvd hd hu.1).trans hle⟩,
      ⟨hv.2.trans hm, (Nat.le_of_dvd hd hv.1).trans hle⟩⟩
  induction n with
  | zero =>
    refine ⟨x.den*y.den, Nat.mul_pos x.den_pos y.den_pos, ?_,
      ⟨dvd_mul_right _ _, hx.norm⟩, ⟨dvd_mul_left _ _, hy.norm⟩⟩
    rw [Nat.mul_zero, Nat.add_zero, pow_add]
    exact Nat.mul_le_mul hx.den hy.den
  | succ n ih =>
    obtain ⟨d, hd, hle, hu, hv⟩ := ih
    rw [bisectLabel]
    refine ⟨d*2*2, by positivity, ?_, halve a hu hv⟩
    rw [show k+k+2*(n+1) = k+k+2*n+1+1 by omega, pow_succ, pow_succ]
    gcongr

def endpointCost (L : ℕ) := L+L+2*(L+1 + L*(simpleBits L L + 2*L))

theorem endpoints (ha : intPoly a ≠ 0) (hdeg : (intPoly a).natDegree ≤ k)
    (hc : ∀ i, |(intPoly a).coeff i| ≤ (2:ℤ)^k) (hx : Sized k x) (hy : Sized k y) :
    Small (endpointCost k) (selectDisk a x y).1 ∧ Small (endpointCost k) (selectDisk a x y).2 := by
  have hw : widthBits x y ≤ k+1 := Nat.succ_le_succ (max_le hx.1 hy.1)
  have hs : sepBits a ≤ k*(simpleBits k k + 2*k) :=
    (sepBits_le ha hc).trans (Nat.mul_le_mul hdeg
      (Nat.add_le_add (simpleBits_mono hdeg le_rfl) (Nat.mul_le_mul_left 2 hdeg)))
  have h : k+k+2*(widthBits x y + sepBits a) ≤ endpointCost k := by
    unfold endpointCost
    gcongr
  have h' := bisect a (Small.of_sized hx) (Small.of_sized hy) (widthBits x y + sepBits a)
  exact ⟨h'.1.mono h, h'.2.mono h⟩

private theorem disk_slots (ha : intPoly a ≠ 0) (hdeg : (intPoly a).natDegree ≤ k)
    (hc : ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^k) (i : ℕ) :
    Small (k + 2*k) ((diskPoly a)[i]?.getD 0) := by
  obtain ⟨B, h⟩ := exists_squarefree_part ha
  have hb := h.coeff_bits ha hc
  have hn : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_dvd_ne_zero ha h.divides)
  have hd : poly (asRat a) ≠ 0 := by
    rw [← cast_intPoly]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℝ)).mpr ha
  have hl := (lc_ne_zero_iff _).mpr ((squarefreePart_eq_zero_iff _).not.mpr hd)
  have he : poly (diskPoly a) = poly (simpleMonic a) := by
    simp only [simpleMonic, diskPoly, if_neg hl, poly_trim]
  have hs := slotBounds_of_scaled hn (hb B.natDegree)
    (by simp : |(1 : ℤ)| ≤ (2 : ℤ)^0) hb (Nat.lt_succ_self B.natDegree)
    (xs := diskPoly a) (by rw [he]; simpa using simpleMonic_identity ha h)
  rw [zero_add] at hs
  exact (Small.of_num (hs i).1 (hs i).2.1).mono (by omega)

private theorem deriv_slot (p : List ℚ) (i : ℕ) :
    (0 :: deriv p)[i]?.getD 0 = p[i]?.getD 0 * (i : ℚ) := by
  cases i with
  | zero => simp
  | succ i =>
    rw [List.getElem?_cons_succ]
    apply Rat.cast_injective (α := ℝ)
    rw [← coeff_poly, poly_deriv, coeff_derivative, coeff_poly, Rat.cast_mul,
      Rat.cast_natCast, Nat.cast_succ]

def termCost (L : ℕ) := L + rootCost L (endpointCost L + (L + 2*L + L))

theorem term_bound (ha : intPoly a ≠ 0) (hdeg : (intPoly a).natDegree ≤ k)
    (hc : ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^k) (hx : Sized k x) (hy : Sized k y)
    {c : ℚ} (hw : Sized k c) :
    PairBound (termCost k)
      (weighted c (rootFraction a (selectDisk a x y).1 (selectDisk a x y).2)) := by
  have hd : poly (asRat a) ≠ 0 := by
    rw [← cast_intPoly]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℝ)).mpr ha
  have hd' : deg (diskPoly a) ≤ k := by
    rw [deg_eq]
    exact (diskPoly_spec a hd).1.trans hdeg
  obtain ⟨hu,hv⟩ := endpoints ha hdeg hc hx hy
  let K := endpointCost k + (k + 2*k + k)
  have hm : endpointCost k ≤ K := Nat.le_add_right _ _
  have hp (i : ℕ) : Small K ((diskPoly a)[i]?.getD 0) :=
    (disk_slots ha hdeg hc i).mono (by unfold K; omega)
  have hq (i : ℕ) (hi : i ≤ deg (diskPoly a)) :
      Small K ((0 :: deriv (diskPoly a))[i]?.getD 0) := by
    have hi' : i ≤ 2 ^ k := (hi.trans hd').trans Nat.lt_two_pow_self.le
    have hi'' : Small k (i : ℚ) := by
      constructor
      · rw [Nat.abs_cast]
        exact_mod_cast hi'
      · rw [Rat.den_natCast]
        exact Nat.one_le_pow _ _ (by decide)
    rw [deriv_slot]
    exact ((disk_slots ha hdeg hc i).mul hi'').mono (Nat.le_add_left _ _)
  have hr := root_bound a (fun i _ => hp i) hq (hu.mono hm) (hv.mono hm)
  exact (hr.mono (rootCost_mono hd' le_rfl)).weighted (Small.of_sized hw)

end PlanarHgas.DenseRat.Height
