import PlanarHgas.RemainderHeight
import PlanarHgas.ClearLists
import PlanarHgas.DenseHermiteLinear

/-!
# Bounds for dense signed remainder sequences

The transition uses the executable list operations `rem` and `neg`.
A common integer multiplier clears the input lists. Multiplying both
inputs by one nonzero scalar multiplies each successive remainder by
that same scalar, so the integer theorem controls rational inputs too.
-/

namespace PlanarHgas.DenseRat

open Polynomial Subdivision Remainder

variable {a b p q r : List ℚ} {j n τ : ℕ}

/-- A prefix of the exact division sequence used by the dense gcd and
Sturm algorithms. The optional minus sign also covers signed sequences. -/
inductive RemChain (a b : List ℚ) : ℕ → List ℚ → List ℚ → Prop
  | start : RemChain a b 0 a b
  | step {j : ℕ} {p q r : List ℚ} (h : RemChain a b j p q)
      (hq : lc q ≠ 0) (hr : r = rem p q ∨ r = neg (rem p q)) : RemChain a b (j+1) q r

private theorem trim_last (a : List ℚ) :
    trim a = [] ∨ ∃ i : ℕ, (trim a).length = i+1 ∧ (trim a)[i]?.getD 0 ≠ 0 := by
  induction a with
  | nil => exact Or.inl rfl
  | cons x a ih =>
    rw [trim]
    cases ha : trim a with
    | nil =>
      by_cases hx : x = 0
      · simp [hx]
      · exact Or.inr ⟨0, by simp [hx], by simp [hx]⟩
    | cons y ys =>
      rw [ha] at ih
      obtain ⟨i,hi,hz⟩ := ih.resolve_left (by simp)
      exact Or.inr ⟨i+1, by simp [hi] at hi ⊢, by simpa using hz⟩

theorem rem_length (p : List ℚ) (hq : lc q ≠ 0) : (rem p q).length ≤ deg q := by
  have hv : rem p q = [] ∨ ∃ i : ℕ, (rem p q).length = i+1 ∧ (rem p q)[i]?.getD 0 ≠ 0 := by
    unfold rem
    exact trim_last _
  rcases hv with he | ⟨i,hi,hz⟩
  · simp [he]
  have hq' := (lc_ne_zero_iff q).mp hq
  have hlt : (poly (rem p q)).degree < ↑(deg q) := by
    rw [poly_rem, deg_eq, ← degree_eq_natDegree hq']
    exact degree_mod_lt _ hq'
  rw [hi]
  by_contra! h
  have hc := (degree_lt_iff_coeff_zero _ _).mp hlt i (by omega)
  rw [coeff_poly, Rat.cast_eq_zero] at hc
  exact hz hc

theorem deg_le_length (p : List ℚ) : deg p ≤ p.length := by
  rw [deg_eq, natDegree_le_iff_degree_le]
  apply le_of_lt
  by_cases hp : poly p = 0
  · simp [hp]
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  simp [coeff_poly, List.getElem?_eq_none hk]

theorem RemChain.length_le (h : RemChain a b j p q) (ha : a.length ≤ n) (hb : b.length ≤ n) :
    p.length ≤ n ∧ q.length ≤ n := by
  induction h with
  | start => exact ⟨ha,hb⟩
  | @step i p q r _ hq hr ih =>
    have he := (rem_length p hq).trans ((deg_le_length q).trans ih.2)
    refine ⟨ih.2, ?_⟩
    rcases hr with rfl | rfl
    · exact he
    · simpa [neg, scale] using he

private theorem scaled_mod {d : ℝ} (hd : d ≠ 0) (p q : ℝ[X]) (hq : q ≠ 0) :
    C d * p % (C d * q) = C d * (p % q) := by
  have he : C d * p % (C d * q) = C d * (p % q) % (C d * q) := by
    apply Polynomial.mod_eq_of_dvd_sub
    rw [← mul_sub, EuclideanDomain.mod_eq_sub_mul_div p q, sub_sub_cancel, ← mul_assoc]
    exact dvd_mul_right _ _
  rw [he, (mod_eq_self_iff (mul_ne_zero (C_ne_zero.mpr hd) hq)).mpr]
  rw [degree_C_mul hd, degree_C_mul hd]
  exact degree_mod_lt _ hq

local notation "ℝ₀" => algebraMap ℚ ℝ
local notation "ℚ₀" => algebraMap ℤ ℚ

private theorem lift_chain {A B : ℚ[X]} {d : ℝ} (hd : d ≠ 0)
    (ha : A.map ℝ₀ = C d * poly a) (hb : B.map ℝ₀ = C d * poly b)
    (h : RemChain a b j p q) :
    ∃ P Q, Remainder.Chain A B j P Q ∧ P.map ℝ₀ = C d * poly p ∧ Q.map ℝ₀ = C d * poly q := by
  induction h with
  | start => exact ⟨A,B,.start,ha,hb⟩
  | @step i p q r _ hq hr ih =>
    obtain ⟨P,Q,ht,hP,hQ⟩ := ih
    have hq' := (lc_ne_zero_iff q).mp hq
    have hne : Q ≠ 0 := by
      intro hz
      rw [hz, Polynomial.map_zero] at hQ
      exact mul_ne_zero (C_ne_zero.mpr hd) hq' hQ.symm
    have he : (P % Q).map ℝ₀ = C d * poly (rem p q) := by
      rw [Polynomial.map_mod, hP, hQ, scaled_mod hd _ _ hq', poly_rem]
    rcases hr with rfl | rfl
    · exact ⟨Q, P % Q, ht.step hne (Or.inl rfl), hQ, he⟩
    · exact ⟨Q, -(P % Q), ht.step hne (Or.inr rfl), hQ,
        by rw [Polynomial.map_neg, he, poly_neg, mul_neg]⟩

private theorem common_height (ha : ∀ y ∈ a, Sized τ y) :
    common a ≤ 2^(a.length*τ) := by
  induction a with
  | nil => simp [common]
  | cons y ys ih =>
    rw [show common (y :: ys) = y.den * common ys by simp [common],
      List.length_cons, Nat.succ_mul, pow_add, mul_comm]
    exact Nat.mul_le_mul (ih (fun _ h => ha _ (List.mem_cons_of_mem _ h)))
      (Nat.size_le.mp (ha y List.mem_cons_self).2).le

private theorem clear_data {d l : ℕ} (ha : ∀ y ∈ a, Sized τ y)
    (hd : d ≤ 2^l) (hc : ∀ y ∈ a, y.den ∣ d) (hn : a.length ≤ n) :
    let A := intPoly (clear d a)
    (A.map ℚ₀).map ℝ₀ = C (d:ℝ) * poly a ∧ A.natDegree ≤ n ∧
      ∀ i, |A.coeff i| ≤ (2:ℤ)^(τ+l) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [Polynomial.map_map, show (ℝ₀).comp ℚ₀ = algebraMap ℤ ℝ by ext; simp]
    exact clear_eq a hc
  · rw [natDegree_le_iff_degree_le]
    apply le_of_lt
    rw [degree_lt_iff_coeff_zero]
    intro i hi
    simp [coeff_intPoly, clear, List.getElem?_eq_none (hn.trans hi)]
  · intro i
    rw [coeff_intPoly]
    by_cases hi : i < a.length
    · rw [clear, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
        abs_mul, Int.abs_natCast, pow_add]
      have ha' := (Nat.size_le.mp (ha _ (List.getElem_mem hi)).1).le
      have hd' := (Nat.div_le_self d a[i].den).trans hd
      rw [← Int.natCast_natAbs]
      exact mul_le_mul (by exact_mod_cast ha') (by exact_mod_cast hd') (by positivity) (by positivity)
    · simp [clear, List.getElem?_eq_none (not_lt.mp hi)]

private theorem unscale_bits {P : ℚ[X]} {d l k : ℕ} (hd : 0 < d) (hd' : d ≤ 2^l)
    (he : P.map ℝ₀ = C (d:ℝ) * poly p) (hp : Remainder.Height k P) :
    ∀ y ∈ p, Sized (k+(l+1)) y := by
  have hs : Sized (l+1) (d:ℚ) := by
    have hm := Nat.size_le.mpr (hd'.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self l)))
    simp [Sized, hm]
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
  have hz := congrArg (fun f : ℝ[X] => f.coeff i) he
  simp only [coeff_map, coeff_C_mul, coeff_poly, List.getElem?_eq_getElem hi, Option.getD_some] at hz
  have hv : p[i] = P.coeff i / (d:ℚ) := by
    rw [eq_div_iff (by positivity : (d:ℚ) ≠ 0), mul_comm]
    have hq : (P.coeff i : ℝ) = d * (p[i] : ℝ) := hz
    exact_mod_cast hq.symm
  rw [hv]
  exact (hp i).div hs

def remBits (n τ : ℕ) :=
  let l := (n+n)*τ
  Remainder.chainBits n (τ+l) + (l+1)

/-- Uniform rational coefficient size for any pair of the executable list
sequence. The bounds allow arbitrary trailing zeros. -/
theorem RemChain.bits (h : RemChain a b j p q) (ha : a.length ≤ n) (hb : b.length ≤ n)
    (ca : ∀ y ∈ a, Sized τ y) (cb : ∀ y ∈ b, Sized τ y) :
    (∀ y ∈ p, Sized (remBits n τ) y) ∧ (∀ y ∈ q, Sized (remBits n τ) y) := by
  let d := common (a++b)
  have hd : 0 < d := common_pos _
  have hc : d ≤ 2^((n+n)*τ) := by
    have hh : ∀ y ∈ a++b, Sized τ y :=
      fun y hy => (List.mem_append.mp hy).elim (ca y) (cb y)
    exact (common_height hh).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by rw [List.length_append]; omega)))
  obtain ⟨hA,hA',cA⟩ := clear_data ca hc
    (fun _ h => dvd_common (List.mem_append_left b h)) ha
  obtain ⟨hB,hB',cB⟩ := clear_data cb hc
    (fun _ h => dvd_common (List.mem_append_right a h)) hb
  obtain ⟨P,Q,hPQ,hP,hQ⟩ := lift_chain (by positivity) hA hB h
  obtain ⟨cp,cq⟩ := hPQ.integer_bits hA' hB' cA cB
  exact ⟨unscale_bits hd hc hP cp, unscale_bits hd hc hQ cq⟩

end PlanarHgas.DenseRat
