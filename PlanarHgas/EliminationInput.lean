import PlanarHgas.EliminationBounds
import PlanarHgas.DenseRemainderTrace
import PlanarHgas.SimpleHeight

/-!
# Size of the rational inputs to the Hermite operator

These estimates use the actual, possibly unnormalised, gcd. Zero padding
does not affect the coefficient bounds. We use the quotient identity
to bound the complementary factor by a full-column-rank system.
-/

namespace PlanarHgas.DenseRat.Elimination

open Subdivision Polynomial

variable {n m b k : ℕ} {x y : List ℚ}

theorem Fits.congr (hx : Fits b x) (h : poly x = poly y) : Fits b y := by
  intro i
  have he : entry y i = entry x i := by
    apply Rat.cast_injective (α := ℝ)
    rw [entry,entry,← coeff_poly,← coeff_poly,h]
  rw [he]
  exact hx i

theorem Fits.trim (hx : Fits b x) : Fits b (DenseRat.trim x) :=
  hx.congr (poly_trim _).symm

def mulBits (n b k : ℕ) := 1 + n*(b+k+1)

/-- A Horner multiplication uses only the length of the left argument
in its coefficient estimate. -/
theorem Fits.mul (hx : Fits b x) (hy : Fits k y) :
    Fits (mulBits x.length b k) (DenseRat.mul x y) := by
  induction x with
  | nil =>
    intro i
    simpa [entry,DenseRat.mul,mulBits] using Sized.zero
  | cons z xs ih =>
    have hz : Sized b z := hx.mem _ List.mem_cons_self
    have ht : Fits b xs := fun i => hx (i+1)
    have hs : Fits (mulBits xs.length b k) (0 :: DenseRat.mul xs y) := by
      intro i
      cases i with
      | zero => exact Sized.zero.mono (by unfold mulBits; omega)
      | succ i => exact ih ht i
    rw [DenseRat.mul]
    exact ((hy.scale hz).add hs).mono
      (by unfold mulBits; rw [List.length_cons,Nat.succ_mul]; omega)

structure Data (n b : ℕ) (x : List ℚ) : Prop where
  degree : deg x ≤ n
  fits : Fits b x

namespace Data

theorem mono (hx : Data n b x) (hn : n ≤ m) (hb : b ≤ k) : Data m k x :=
  ⟨hx.degree.trans hn,hx.fits.mono hb⟩

theorem trim_length (hx : Data n b x) : (trim x).length ≤ n+1 :=
  (trim_length_le x).trans (Nat.succ_le_succ (by rw [← deg_eq]; exact hx.degree))

theorem sub (hx : Data n b x) (hy : Data n b y) :
    Data n (b+b+1) (DenseRat.sub x y) := by
  refine ⟨?_,hx.fits.add hy.fits.neg⟩
  rw [deg_eq,poly_sub]
  apply (natDegree_sub_le _ _).trans
  rw [← deg_eq,← deg_eq]
  exact max_le hx.degree hy.degree

theorem mul (hx : Data n b x) (hy : Data m k y) :
    Data (n+m) (mulBits (n+1) b k) (DenseRat.mul x y) := by
  refine ⟨?_,?_⟩
  · rw [deg_eq,poly_mul]
    apply natDegree_mul_le.trans
    rw [← deg_eq,← deg_eq]
    exact Nat.add_le_add hx.degree hy.degree
  · have h := hx.fits.trim.mul hy.fits
    exact (h.congr (by rw [poly_mul,poly_trim,poly_mul])).mono
      (by unfold mulBits; have := hx.trim_length; gcongr)

theorem deriv (hx : Data n b x) : Data n (b+(n+1)) (DenseRat.deriv x) := by
  have hd : deg (DenseRat.deriv x) ≤ n := by
    rw [deg_eq,poly_deriv]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans
      (by rw [← deg_eq]; exact hx.degree))
  refine ⟨hd,fun i => ?_⟩
  by_cases hi : i ≤ n
  · have he : entry (DenseRat.deriv x) i = entry x (i+1) * ((i+1 : ℕ) : ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      rw [entry,entry,Rat.cast_mul,← coeff_poly,← coeff_poly,poly_deriv,coeff_derivative]
      simp
    have hs : Sized (n+1) ((i+1 : ℕ) : ℚ) := by
      simp only [Sized,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast,Nat.size_one]
      exact ⟨Nat.size_le.mpr (lt_of_le_of_lt (Nat.succ_le_succ hi) Nat.lt_two_pow_self),by omega⟩
    rw [he]
    exact (hx.fits _).mul hs
  · have he : entry (DenseRat.deriv x) i = 0 := by
      apply Rat.cast_injective (α := ℝ)
      rw [deg_eq] at hd
      rw [entry,← coeff_poly,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hi)),
        Rat.cast_zero]
    rw [he]
    exact Sized.zero.mono (by omega)

theorem rem (hx : Data n b x) (hy : Data n b y) (hne : poly y ≠ 0) :
    Data n (remBits (n+1) b) (DenseRat.rem x y) := by
  have hl := (rem_length x ((lc_ne_zero_iff _).mpr hne)).trans hy.degree
  have hne' : lc (trim y) ≠ 0 := (lc_ne_zero_iff _).mpr (by rwa [poly_trim])
  have h : RemChain (trim x) (trim y) 1 (trim y) (DenseRat.rem (trim x) (trim y)) :=
    RemChain.start.step hne' (Or.inl rfl)
  have hu := (h.bits hx.trim_length hy.trim_length hx.fits.trim.mem hy.fits.trim.mem).2
  exact ⟨(deg_le_length _).trans hl,
    (Fits.of_mem (by unfold remBits; dsimp only; omega) hu).congr
      (by rw [poly_rem,poly_trim,poly_trim,poly_rem])⟩

theorem gcd (hx : Data n b x) (hy : Data n b y) (hne : poly x ≠ 0) :
    Data n (remBits (n+1) b) (DenseRat.gcd x y) := by
  have hu := gcd_bits hx.trim_length hy.trim_length hx.fits.trim.mem hy.fits.trim.mem
  refine ⟨?_,(Fits.of_mem (by unfold remBits; dsimp only; omega) hu).congr
    (by rw [poly_gcd,poly_trim,poly_trim,poly_gcd])⟩
  rw [deg_eq,poly_gcd]
  exact (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) hne).trans
    (by rw [← deg_eq]; exact hx.degree)

private noncomputable def leftMul (G : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := G * P
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

/-- Both polynomial factors can carry rational denominators. The
complementary factor is determined by the multiplication equations. -/
theorem complement (hx : Data n b x) (hy : Data n k y) {z : List ℚ}
    (hne : poly y ≠ 0) (hz : deg z ≤ n) (h : poly y * poly z = poly x) :
    Data n (solutionBits (n+1) (b+k)) z := by
  let L := leftMul (poly y)
  have hf : Represents (DenseRat.mul y) L := fun u => poly_mul y u
  have hk : Independent (n+1) L := by
    intro p _ hp
    exact (mul_eq_zero.mp (show poly y * p = 0 from hp)).resolve_left hne
  have he : ∃ p ∈ degreeLT ℝ (n+1), L p = poly x := by
    refine ⟨poly z,mem_degreeLT.mpr (degree_le_natDegree.trans_lt ?_),h⟩
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (by rw [← deg_eq]; exact hz))
  have hc : Columns (n+1) (b+k) (DenseRat.mul y) := by
    intro i _ j
    have hh : poly (DenseRat.mul y (basis i)) = poly (shift i y) := by
      rw [poly_mul,basis_poly,poly_shift,mul_comm]
    apply Fits.congr (y := DenseRat.mul y (basis i)) _ hh.symm j
    apply Fits.of_mem ((hy.fits 0).pos.trans_le (Nat.le_add_left _ _))
    intro w hw
    simp only [shift,List.mem_append,List.mem_replicate] at hw
    rcases hw with ⟨_,rfl⟩|hw
    · exact Sized.zero.mono ((hy.fits 0).pos.trans_le (Nat.le_add_left _ _))
    · exact (hy.fits.mem _ hw).mono (Nat.le_add_left _ _)
  have hb := solve_bits hf hk he hc (hx.fits.mono (Nat.le_add_right _ _))
  have hsol := (linearSolve_spec _ _ _ L hf he).2
  exact ⟨hz,hb.congr (mul_left_cancel₀ hne (hsol.trans h.symm))⟩

end Data

def factorBits (n b : ℕ) := remBits (n+1) (b+n.succ)

theorem factors {d : List ℚ} (hd : Data n b d) (hne : poly d ≠ 0) :
    Data n (factorBits n b) (gcd d (deriv d)) ∧
      Data n (solutionBits (n+1) (b + factorBits n b)) (squarefreePart d) := by
  have hg := (hd.mono le_rfl (Nat.le_add_right b (n+1))).gcd hd.deriv hne
  have he : poly (gcd d (deriv d)) * poly (squarefreePart d) = poly d := by
    rw [poly_gcd,poly_deriv,gcd_mul_squarefreePart]
  exact ⟨hg,hd.complement hg (left_ne_zero_of_mul (he.trans_ne hne))
    ((deg_squarefreePart_le d).trans hd.degree) he⟩

end PlanarHgas.DenseRat.Elimination
