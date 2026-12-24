import PlanarHgas.DenseMobius
import PlanarHgas.DenseDiv
import PlanarHgas.ClearLists

/-!
# An executable rational integral for a selected algebraic root

We take a square-free part before using the logarithmic derivative, so a
repeated input root contributes exactly once. Normalizing the leading
coefficient removes the scalar left by the rational Euclidean algorithm.
-/

namespace PlanarHgas.DenseRat

open Polynomial MeasureTheory

abbrev Fraction := List ℚ × List ℚ

/-- A dense rational quotient with integral `π x` and denominator degree at most `n`. -/
structure Integrates (p : Fraction) (x : ℝ) (n : ℕ) : Prop where
  bound : (poly p.2).natDegree ≤ n
  gap : (poly p.1).natDegree + 2 ≤ (poly p.2).natDegree
  pos : ∀ t : ℝ, 0 < (poly p.2).eval t
  value : (∫ t : ℝ, (poly p.1).eval t / (poly p.2).eval t) = Real.pi * x

/-- A constant multiple of a quotient. -/
def weighted (c : ℚ) (p : Fraction) : Fraction := (scale c p.1, p.2)

/-- Addition by a common denominator. -/
def combine (p q : Fraction) : Fraction :=
  (add (mul p.1 q.2) (mul p.2 q.1), mul p.2 q.2)

/-- The rational offset is represented using the integral of `1 / (1 + t²)`. -/
def offsetFraction (b : ℚ) : Fraction := ([b], [1,0,1])

variable {p q : Fraction} {x y : ℝ} {m n : ℕ}

theorem Integrates.weighted (hp : Integrates p x m) (c : ℚ) :
    Integrates (weighted c p) ((c : ℝ) * x) m := by
  refine ⟨hp.bound, ?_, hp.pos, ?_⟩
  · dsimp only [DenseRat.weighted]
    rw [poly_scale]
    exact (Nat.add_le_add_right (natDegree_C_mul_le _ _) 2).trans hp.gap
  · simp only [DenseRat.weighted, poly_scale, eval_mul, eval_C, mul_div_assoc]
    rw [integral_const_mul, hp.value, mul_left_comm]

theorem Integrates.integrable (hp : Integrates p x m) :
    Integrable (fun t : ℝ => (poly p.1).eval t / (poly p.2).eval t) :=
  (intsign_field (Or.inr hp.gap) (fun t => (hp.pos t).ne')).2.1

theorem Integrates.combine (hp : Integrates p x m) (hq : Integrates q y n) :
    Integrates (combine p q) (x + y) (m + n) := by
  constructor
  · dsimp only [DenseRat.combine]
    rw [poly_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add hp.bound hq.bound)
  · dsimp only [DenseRat.combine]
    have h1 := hp.gap
    have h2 := hq.gap
    have hd : poly p.2 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    have he : poly q.2 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    rw [poly_add, poly_mul, poly_mul, poly_mul, natDegree_mul hd he]
    have hnum := (natDegree_add_le (poly p.1 * poly q.2) (poly p.2 * poly q.1)).trans
      (max_le_max natDegree_mul_le natDegree_mul_le)
    omega
  · intro t
    dsimp only [DenseRat.combine]
    rw [poly_mul, eval_mul]
    exact mul_pos (hp.pos t) (hq.pos t)
  · rw [mul_add, ← hp.value, ← hq.value, ← integral_add hp.integrable hq.integrable]
    congr 1
    funext t
    simp only [DenseRat.combine, poly_add, poly_mul, eval_add, eval_mul]
    exact (div_add_div _ _ (hp.pos t).ne' (hq.pos t).ne').symm

theorem offsetFraction_spec (b : ℚ) : Integrates (offsetFraction b) b 2 := by
  have ha : poly [b] = C (b : ℝ) := by simp [poly_cons]
  have hd : poly [1,0,1] = 1 + X ^ 2 := by simp [poly_cons, sq]
  have hdeg : (poly [1,0,1]).natDegree = 2 := by
    rw [hd, natDegree_add_eq_right_of_natDegree_lt (by simp)]
    simp
  refine ⟨hdeg.le, ?_, ?_, ?_⟩
  · simp [offsetFraction, ha, hdeg]
  · intro t
    simp [offsetFraction, hd]
    positivity
  · simp only [offsetFraction, ha, hd, eval_C, eval_add, eval_one, eval_pow, eval_X,
      div_eq_mul_inv]
    rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]

/-- The monic square-free polynomial used to construct the kernel. -/
def diskPoly (a : List ℤ) : List ℚ :=
  let p := squarefreePart (asRat a)
  scale (lc p)⁻¹ p

theorem diskPoly_spec (a : List ℤ) (ha : poly (asRat a) ≠ 0) :
    (poly (diskPoly a)).natDegree ≤ (intPoly a).natDegree ∧
    ((poly (diskPoly a)).map (algebraMap ℝ ℂ)).Separable ∧
    ∀ z : ℂ, ((poly (diskPoly a)).map (algebraMap ℝ ℂ)).eval z = 0 ↔
      ((intPoly a).map (algebraMap ℤ ℂ)).eval z = 0 := by
  let p := squarefreePart (asRat a)
  have hp : poly p ≠ 0 := (squarefreePart_eq_zero_iff _).not.mpr ha
  have hc : (↑((lc p)⁻¹) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr
    (inv_ne_zero ((lc_ne_zero_iff _).mpr hp))
  have he : poly (diskPoly a) = C (↑((lc p)⁻¹) : ℝ) * poly p := poly_scale _ _
  rw [he, natDegree_C_mul hc]
  refine ⟨?_, (Polynomial.Separable.unit_mul (isUnit_C.mpr hc.isUnit)
    (separable_squarefreePart ha)).map, fun z => ?_⟩
  · rw [← deg_asRat, deg_eq]
    exact natDegree_squarefreePart_le _
  · rw [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, mul_eq_zero,
      or_iff_right ((_root_.map_ne_zero (algebraMap ℝ ℂ)).mpr hc),
      squarefreePart_roots_map, ← cast_intPoly, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

private theorem eval_real (P : ℝ[X]) (t : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (t : ℂ) = 0 ↔ P.eval t = 0 := by
  rw [eval_map]
  change P.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ t) = 0 ↔ _
  rw [eval₂_at_apply, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]

/-- The radius compensates for the Jacobian in the Möbius kernel. -/
def rootFraction (a : List ℤ) (u v : ℚ) : Fraction :=
  weighted ((v - u) / 2) (Mobius.kernel (diskPoly a) u v)

theorem rootFraction_spec {a : List ℤ} {l r u v : ℚ}
    (hx : (RootLabel.mk (intPoly a) l r).represents x) (hu : (u : ℝ) < x) (hv : x < (v : ℝ))
    (hisol : ∀ z : ℂ, ((intPoly a).map (algebraMap ℤ ℂ)).eval z = 0 →
      z ≠ (x : ℂ) → diskTest u v z < 0) :
    Integrates (rootFraction a u v) x (2 * (intPoly a).natDegree + 4) := by
  have ha : poly (asRat a) ≠ 0 := by
    intro h
    apply hx.2.1
    change ((intPoly a).map (algebraMap ℤ ℝ)).eval (l : ℝ) = 0
    rw [cast_intPoly, h, eval_zero]
  obtain ⟨hdeg, hs, hroots⟩ := diskPoly_spec a ha
  let p := diskPoly a
  let P := (poly p).map (algebraMap ℝ ℂ)
  have hp : poly p ≠ 0 := fun h => hs.ne_zero (by change P = 0; simp [P, h])
  have hx' : P.eval (x : ℂ) = 0 := by
    apply (hroots _).mpr
    rw [IsScalarTower.algebraMap_eq ℤ ℝ ℂ, ← Polynomial.map_map, eval_real]
    exact hx.2.2.2.1
  have hv' : P.eval (↑(v : ℝ) : ℂ) ≠ 0 := by
    intro he
    have hh := hisol _ ((hroots _).mp he) (Complex.ofReal_injective.ne hv.ne')
    simp [diskTest] at hh
  have ho (z : ℂ) (hz : z ∈ P.roots) (hne : z ≠ (x : ℂ)) : diskTest u v z < 0 :=
    hisol z ((hroots _).mp ((mem_roots hs.ne_zero).mp hz)) hne
  obtain ⟨hn, hi⟩ := root_integral hs.ne_zero hs hv' hx' hu hv ho
  obtain ⟨hd, hA, hpos, heval⟩ := Mobius.kernel_spec p u v hp
    ((eval_real (poly p) v).not.mp hv') hn
  let k := Mobius.kernel p u v
  have hgap : (poly k.1).natDegree + 2 ≤ (poly k.2).natDegree := by
    unfold k
    omega
  have hint := (intsign_field (Or.inr hgap) (fun t => (hpos t).ne')).2.1
  have hk : Integrates k (2 * x / ((v : ℝ) - u)) (2 * (intPoly a).natDegree + 4) := by
    refine ⟨hd.trans_le ?_, hgap, hpos, ?_⟩
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hdeg) _
    · unfold k at hint ⊢
      simp_rw [heval] at hint ⊢
      exact hi.realPart hint
  have he : (↑((v - u) / 2 : ℚ) : ℝ) * (2 * x / ((v : ℝ) - u)) = x := by
    push_cast
    have hne := (sub_pos.mpr (hu.trans hv)).ne'
    field_simp
  have hm := hk.weighted ((v - u) / 2)
  rw [he] at hm
  exact hm

end PlanarHgas.DenseRat
