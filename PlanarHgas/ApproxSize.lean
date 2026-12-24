import PlanarHgas.ProductApprox
import PlanarHgas.AlgDiskHeight

/-! Bit sizes of the rational approximations used for labelled roots. -/

namespace PlanarHgas.DenseRat

open Subdivision Height

variable {L M b d : ℕ} {s : Summand}

/-- The magnitude bound and the denominator bound together control
the numerator of the reduced fraction. -/
theorem Height.Small.sized {q : ℚ} (h : Small L q) : Sized (2*L+1) q := by
  have hn : |(q.num : ℚ)| ≤ (2 : ℚ)^(2*L) := by
    have he := congrArg abs (Rat.num_div_den q)
    rw [abs_div, Nat.abs_cast] at he
    rw [two_mul, pow_add]
    apply ((div_le_iff₀ (by exact_mod_cast q.den_pos : (0 : ℚ) < q.den)).mp
      (he.le.trans h.norm)).trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.den) (by positivity)
  have hu : q.num.natAbs ≤ 2^(2*L) := by
    have hz : |q.num| ≤ (2 : ℤ)^(2*L) := by exact_mod_cast hn
    rw [← Int.natCast_natAbs] at hz
    exact_mod_cast hz
  exact ⟨(Nat.size_le_size hu).trans_eq Nat.size_pow,
    ((Nat.size_le_size h.den).trans_eq Nat.size_pow).trans (by omega)⟩

theorem coarse_le (hl : Sized L s.2.2.1) (hr : Sized L s.2.2.2) :
    coarse s ≤ L+1 :=
  Nat.succ_le_succ (max_le hl.1 hr.1)

def approxBits (L b : ℕ) := 2 * (L+L+2*(L+1+b)) + 1

theorem approxBits_mono (h : L ≤ M) (hb : b ≤ d) : approxBits L b ≤ approxBits M d := by
  unfold approxBits
  gcongr

theorem bisect_size {x y : ℚ} (a : List ℤ) (hl : Sized L x) (hr : Sized L y) (n : ℕ) :
    Sized (2 * (L+L+2*n) + 1) (bisectLabel a x y n).1 ∧
    Sized (2 * (L+L+2*n) + 1) (bisectLabel a x y n).2 := by
  have h := bisect a (Small.of_sized hl) (Small.of_sized hr) n
  exact ⟨h.1.sized, h.2.sized⟩

theorem approx_size (hl : Sized L s.2.2.1) (hr : Sized L s.2.2.2) (b : ℕ) :
    Sized (approxBits L b) (approx s b) := by
  have h := bisect_size s.2.1 hl hr (coarse s + b)
  have hc := coarse_le hl hr
  exact h.1.mono (by unfold approxBits; omega)

end PlanarHgas.DenseRat
