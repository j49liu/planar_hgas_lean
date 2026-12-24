import PlanarHgas.InputChecks

/-! Clearing a common denominator on two rational coefficient lists. -/

namespace PlanarHgas.DenseRat
open Polynomial

def common (a : List ℚ) : ℕ := (a.map Rat.den).prod

def clear (d : ℕ) (a : List ℚ) : List ℤ :=
  a.map (fun q => q.num * ((d / q.den : ℕ) : ℤ))

theorem common_pos (a : List ℚ) : 0 < common a := by
  induction a with
  | nil => simp [common]
  | cons x a ih =>
    rw [show common (x :: a) = x.den * common a by simp [common]]
    exact Nat.mul_pos x.den_pos ih

theorem dvd_common {a : List ℚ} {x : ℚ} (h : x ∈ a) : x.den ∣ common a :=
  List.dvd_prod (List.mem_map_of_mem h)

theorem clear_coeff (x : ℚ) (d : ℕ) (h : x.den ∣ d) :
    ((x.num * ((d / x.den : ℕ) : ℤ) : ℤ) : ℝ) = (d : ℝ)*x := by
  rw [Int.cast_mul,Int.cast_natCast,Rat.cast_def]
  have hn : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hd : ((d / x.den : ℕ) : ℝ) * x.den = d := by exact_mod_cast Nat.div_mul_cancel h
  field_simp
  linear_combination x.num * hd

theorem clear_eq (a : List ℚ) {d : ℕ} (h : ∀ x ∈ a, x.den ∣ d) :
    (intPoly (clear d a)).map (algebraMap ℤ ℝ) = C (d : ℝ) * poly a := by
  induction a with
  | nil => simp [intPoly,clear]
  | cons x a ih =>
    have hc := clear_coeff x d (h x List.mem_cons_self)
    rw [show clear d (x::a) = (x.num * ((d / x.den : ℕ) : ℤ)) :: clear d a by rfl,
      intPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), poly_cons, mul_add, ← C_mul]
    rw [← hc]
    congr 1
    ring

def clearPair (a b : List ℚ) : List ℤ × List ℤ :=
  let d := common (a ++ b)
  (clear d a, clear d b)

noncomputable def pair (p : List ℤ × List ℤ) : IntegralInput :=
  ⟨intPoly p.1,intPoly p.2⟩

theorem clearPair_eq (a b : List ℚ) :
    ∃ d : ℝ, 0 < d ∧ (pair (clearPair a b)).num = C d * poly a ∧
      (pair (clearPair a b)).den = C d * poly b := by
  refine ⟨common (a ++ b),by exact_mod_cast common_pos _,?_,?_⟩
  · exact clear_eq a (d := common (a ++ b)) fun x hx => dvd_common (List.mem_append_left _ hx)
  · exact clear_eq b (d := common (a ++ b)) fun x hx => dvd_common (List.mem_append_right _ hx)

theorem clearPair_value (a b : List ℚ) :
    (pair (clearPair a b)).value = ∫ t : ℝ, (poly a).eval t / (poly b).eval t := by
  obtain ⟨d,hd,ha,hb⟩ := clearPair_eq a b
  simp only [IntegralInput.value,ha,hb,eval_mul,eval_C,mul_div_mul_left _ _ hd.ne']


theorem clearPair_valid {a b : List ℚ}
    (hgap : poly a = 0 ∨ (poly a).natDegree + 2 ≤ (poly b).natDegree)
    (hne : ∀ t, (poly b).eval t ≠ 0) : (pair (clearPair a b)).valid := by
  obtain ⟨d,hd,ha,hb⟩ := clearPair_eq a b
  let q := pair (clearPair a b)
  have gap : q.num = 0 ∨ q.num.natDegree + 2 ≤ q.den.natDegree := by
    unfold q
    rw [ha,hb,natDegree_C_mul hd.ne',natDegree_C_mul hd.ne']
    exact hgap.imp_left fun h => by rw [h,mul_zero]
  constructor
  · have hi := FaithfulSMul.algebraMap_injective ℤ ℝ
    simpa only [q,IntegralInput.num,IntegralInput.den,Polynomial.map_eq_zero_iff hi,
      natDegree_map_eq_of_injective hi] using gap
  · intro t
    rw [hb,eval_mul,eval_C]
    exact mul_ne_zero hd.ne' (hne t)

end PlanarHgas.DenseRat
