import PlanarHgas.EliminationInput
import PlanarHgas.EliminationCost

/-!
# Applying the elimination bounds to the executable Hermite reduction

The columns are the actual remainders modulo the square of the gcd.
Their independence follows from the impossibility of a nontrivial
proper rational derivative with only simple poles.
-/

namespace PlanarHgas.DenseRat.Elimination

open Polynomial Subdivision

variable {n b : ℕ} {a d g r p : List ℚ}

def rhs (a g : List ℚ) := rem (mul a g) (mul g g)

def column (g r p : List ℚ) :=
  rem (mul (sub (mul (deriv p) g) (mul p (deriv g))) r) (mul g g)

theorem primitive_eq (a g r : List ℚ) :
    primitiveNum a g r = linearSolve (deg g) (column g r) (rhs a g) := rfl

def productBits (n b : ℕ) := mulBits (n+1) (b+(n+1)) (b+(n+1))

def dividendBits (n b : ℕ) :=
  let h := productBits n b
  mulBits (n+n+1) (h+h+1) b + h

def columnBits (n b : ℕ) := remBits (n+n+n+1) (dividendBits n b)

private theorem product_bound (ha : Data n b a) (hg : Data n b g) :
    Data (n+n+n) (dividendBits n b) (mul a g) := by
  have h := ha.mono le_rfl (Nat.le_add_right b (n+1))
  have h' := hg.mono le_rfl (Nat.le_add_right b (n+1))
  exact (h.mul h').mono (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem rhs_data (ha : Data n b a) (hg : Data n b g) (hne : poly g ≠ 0) :
    Data (n+n+n) (columnBits n b) (rhs a g) :=
  (product_bound ha hg).rem (product_bound hg hg) (by rw [poly_mul]; exact mul_ne_zero hne hne)

theorem column_data (hg : Data n b g) (hr : Data n b r) (hp : Data n b p)
    (hne : poly g ≠ 0) : Data (n+n+n) (columnBits n b) (column g r p) := by
  have h₁ := hp.deriv.mul (hg.mono le_rfl (Nat.le_add_right b (n+1)))
  have h₂ := (hp.mono le_rfl (Nat.le_add_right b (n+1))).mul hg.deriv
  have hc := (h₁.sub h₂).mul hr
  exact (hc.mono le_rfl (Nat.le_add_right _ _)).rem (product_bound hg hg)
    (by rw [poly_mul]; exact mul_ne_zero hne hne)

private noncomputable def operator (G B : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := ((P.derivative * G - P * G.derivative) * B) % (G ^ 2)
  map_add' P Q := by
    simp only [map_add, add_mul, add_sub_add_comm, Polynomial.add_mod]
  map_smul' t P := by
    simp only [derivative_smul, smul_mul_assoc, ← smul_sub, Polynomial.mod_def,
      smul_modByMonic, RingHom.id_apply]

private theorem represents (g r : List ℚ) :
    Represents (column g r) (operator (poly g) (poly r)) := by
  intro p
  simp only [column,poly_rem,poly_mul,poly_sub,poly_deriv,sq,operator,LinearMap.coe_mk,
    AddHom.coe_mk]

private theorem independent (hg : poly g ≠ 0) (hr : Squarefree (poly r)) :
    Independent (deg g) (operator (poly g) (poly r)) := by
  intro P hp he
  change ((P.derivative * poly g - P * (poly g).derivative) * poly r) % (poly g ^ 2) = 0 at he
  rw [sq] at he
  rw [mem_degreeLT,deg_eq,← degree_eq_natDegree hg] at hp
  exact eq_zero_of_dvd_of_degree_lt
    (Hermite.no_simple_derivative hg hr (EuclideanDomain.mod_eq_zero.mp he)) hp

private theorem consistent (a : List ℚ) (hg : poly g ≠ 0) (hr : Squarefree (poly r))
    {k : ℕ} (hd : poly g ∣ poly r ^ k) :
    ∃ P ∈ degreeLT ℝ (deg g), operator (poly g) (poly r) P = poly (rhs a g) := by
  obtain ⟨P,W,hP,he⟩ := Hermite.solve (poly a) hg hr hd
  refine ⟨P,?_,?_⟩
  · rw [mem_degreeLT,deg_eq,← degree_eq_natDegree hg]; exact hP
  · rw [rhs,poly_rem,poly_mul,poly_mul,← sq]
    symm
    apply Polynomial.mod_eq_of_dvd_sub
    rw [he,add_sub_cancel_left]
    exact dvd_mul_left _ _

theorem hermite_system (ha : Data n b a) (hg : Data n b g) (hr : Data n b r)
    (hne : poly g ≠ 0) (hs : Squarefree (poly r)) {k : ℕ} (hd : poly g ∣ poly r ^ k) :
    System (deg g) (columnBits n b) (column g r) (rhs a g) := by
  refine ⟨?_,(rhs_data ha hg hne).fits,operator (poly g) (poly r),represents g r,
    independent hne hs,consistent a hne hs hd⟩
  intro j hj
  have h : Data n b (basis j) :=
    ⟨by rw [deg_eq,basis_poly,natDegree_X_pow]; exact hj.le.trans hg.degree,
      (basis_fits j).mono (ha.fits 0).pos⟩
  exact (column_data hg hr h hne).fits

def initialBits (n b : ℕ) :=
  let h := factorBits n b
  b + h + solutionBits (n+1) (b+h)

def systemBits (n b : ℕ) := columnBits n (initialBits n b)

/-- The coefficients of the input polynomials need only have bounded
height and degree. Trailing zero padding is allowed, and the denominator
may have arbitrary multiplicities. -/
theorem primitive_system (ha : Data n b a) (hd : Data n b d) (hne : poly d ≠ 0) :
    let G := gcd d (deriv d)
    let B := squarefreePart d
    System (deg G) (systemBits n b) (column G B) (rhs a G) := by
  intro G B
  obtain ⟨hg,hr⟩ := factors hd hne
  have he : poly G * poly B = poly d := by
    unfold G B
    rw [poly_gcd,poly_deriv,gcd_mul_squarefreePart]
  obtain ⟨k,hk⟩ := squarefreePart_cover hne
  have hdvd : poly G ∣ poly B ^ k := (show poly G ∣ poly d from ⟨poly B,he.symm⟩).trans hk
  have h₁ : b ≤ initialBits n b := by unfold initialBits; dsimp only; omega
  have h₂ : factorBits n b ≤ initialBits n b := by unfold initialBits; dsimp only; omega
  exact hermite_system (ha.mono le_rfl h₁) (hg.mono le_rfl h₂)
    (hr.mono le_rfl (Nat.le_add_left _ _)) (left_ne_zero_of_mul (he.trans_ne hne))
    (separable_squarefreePart hne).squarefree hdvd

theorem primitive_bits (ha : Data n b a) (hd : Data n b d) (hne : poly d ≠ 0) :
    let G := gcd d (deriv d)
    Fits (solutionBits n (systemBits n b)) (primitiveNum a G (squarefreePart d)) := by
  intro G
  rw [primitive_eq]
  have h := (primitive_system ha hd hne).solution Path.start
  exact h.mono (solutionBits_mono (factors hd hne).1.degree le_rfl)

end PlanarHgas.DenseRat.Elimination
