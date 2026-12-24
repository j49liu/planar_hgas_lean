import PlanarHgas.DenseRemainderTrace
import PlanarHgas.AlgHeight

/-!
# Bit costs within a single polynomial division

A row of long division has one common denominator. The leading
coefficient therefore already uses a divisor of that denominator.
A cancellation only introduces the denominator of the fixed divisor
and the numerator of its leading coefficient as extra factors.
-/

namespace PlanarHgas.DenseRat.LongDivision

open Polynomial Subdivision Height

variable {a b : List ℚ} {x : ℚ} {k l d e n τ : ℕ}

def Row (k : ℕ) (a : List ℚ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ 2^k ∧ Bound d k a

theorem Row.mono (h : Row k a) (hk : k ≤ l) : Row l a := by
  obtain ⟨d,hd,hd',ha⟩ := h
  exact ⟨d,hd,hd'.trans (Nat.pow_le_pow_right (by decide) hk),ha.mono dvd_rfl hk⟩

theorem Row.bits (h : Row k a) : ∀ y ∈ a, Sized (k+k+1) y := by
  obtain ⟨d,hd,hd',ha⟩ := h
  intro y hy
  have hden := (Nat.le_of_dvd hd (ha.den _ hy)).trans hd'
  have hu : |(y.num:ℚ)| ≤ (2:ℚ)^(k+k) := by
    have he : (y.num:ℚ) = y * y.den :=
      ((div_eq_iff (by exact_mod_cast y.den_ne_zero : (y.den:ℚ) ≠ 0)).mp (Rat.num_div_den y))
    rw [he, abs_mul, Nat.abs_cast, pow_add]
    exact mul_le_mul ((le_mass hy).trans ha.norm) (by exact_mod_cast hden)
      (by positivity) (by positivity)
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hu
  exact ⟨Nat.size_le.mpr ((show y.num.natAbs ≤ 2^(k+k) by exact_mod_cast hu).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))),
    Nat.size_le.mpr (hden.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))⟩

theorem lc_mem (ha : lc a ≠ 0) : lc a ∈ a := by
  have he : lc a = a[deg a]?.getD 0 := by
    apply Rat.cast_injective (α := ℝ)
    rw [lc_eq, deg_eq, ← coeff_poly]
    rfl
  rw [he] at ha ⊢
  by_cases h : deg a < a.length
  · rw [List.getElem?_eq_getElem h]
    exact List.getElem_mem h
  · simp [List.getElem?_eq_none (not_lt.mp h)] at ha

theorem abs_sized (h : Sized k x) : |x| ≤ 2^k := by
  have he := (Nat.size_le.mp h.1).le
  have ha : |(x.num:ℚ)| ≤ (2:ℚ)^k := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast he
  have hu := congrArg abs (Rat.num_div_den x)
  rw [abs_div, Nat.abs_cast] at hu
  rw [← hu]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast x.den_pos)).trans ha

def inputCost (n τ : ℕ) := n*(τ+1) + τ

theorem input (hn : a.length ≤ n) (h : ∀ y ∈ a, Sized τ y) : Row (inputCost n τ) a := by
  have hd : common a ≤ 2^(a.length*τ) ∧ mass a ≤ 2^(a.length + τ) := by
    clear hn
    induction a with
    | nil => simp [common,mass]
    | cons y ys ih =>
      obtain ⟨hd,hm⟩ := ih (fun _ h' => h _ (List.mem_cons_of_mem _ h'))
      have hy := h y List.mem_cons_self
      rw [show common (y::ys) = y.den * common ys by simp [common], mass, List.length_cons,
        Nat.succ_mul, pow_add, mul_comm, Nat.succ_add, pow_succ, mul_two]
      exact ⟨Nat.mul_le_mul hd (Nat.size_le.mp hy.2).le,
        add_le_add ((abs_sized hy).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))) hm⟩
  have hk : n*τ+n+τ = inputCost n τ := by unfold inputCost; ring
  exact ⟨common a,common_pos _,hd.1.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_right _ hn).trans (by omega))),
    ⟨by omega,hd.2.trans (pow_le_pow_right₀ (by norm_num) (by omega)), fun _ hy => dvd_common hy⟩⟩

private theorem scaled (ha : Bound d k a) (hx : |x| ≤ 2^l) (hd : x.den ∣ e) :
    Bound (e*d) (l+k) (scale x a) := by
  have he : mass (scale x a) = |x| * mass a := by
    clear ha
    induction a with
    | nil => simp [scale, mass]
    | cons y a ih =>
      change mass (x*y :: scale x a) = _
      rw [mass, mass, abs_mul, ih, mul_add]
  refine ⟨by simpa [scale] using ha.len.trans (Nat.le_add_left k l), ?_, ha.den.scale hd⟩
  rw [he, pow_add]
  exact mul_le_mul hx ha.norm (mass_nonneg _) (by positivity)

private theorem shifted (ha : Bound d k a) {i : ℕ} (hi : i ≤ n) : Bound d (k+n) (shift i a) := by
  have he : mass (shift i a) = mass a ∧ Clears d (shift i a) := by
    clear hi
    induction i with
    | zero => exact ⟨rfl,ha.den⟩
    | succ i ih =>
      change mass (0 :: shift i a) = _ ∧ Clears d (0 :: shift i a)
      exact ⟨by rw [mass,abs_zero,zero_add,ih.1],ih.2.cons (by simp)⟩
  exact ⟨by simp [shift]; have := ha.len; omega,
    he.1.trans_le (ha.norm.trans (pow_le_pow_right₀ (by norm_num) (by omega))),he.2⟩

/-- The first branch is the shifted update for remainder computation.
The second is the monomial product used when computing a quotient. -/
def Cancel (a b c : List ℚ) : Prop :=
  let i := deg a - deg b
  let r := lc a / lc b
  c = sub a (shift i (scale r b)) ∨ c = sub a (mul (shift i [r]) b)

variable {c : List ℚ}

theorem cancel_row (ha : Row k a) (hb : Row l b) (hpa : lc a ≠ 0)
    (ht : Sized τ (lc b)) (hn : deg a ≤ n) (hc : Cancel a b c) :
    Row (k+τ+1+n+l+1) c := by
  obtain ⟨d, hd, hd', hA⟩ := ha
  obtain ⟨e, he, he', hB⟩ := hb
  let r := lc a / lc b
  let D := d * ((lc b)⁻¹).den
  have hD : 0 < D := Nat.mul_pos hd (Rat.den_pos _)
  have hD' : D ≤ 2^(k+τ) := by
    rw [pow_add]
    exact Nat.mul_le_mul hd' (Nat.size_le.mp ht.inv.2).le
  have hr' : r = lc a * (lc b)⁻¹ := div_eq_mul_inv _ _
  have hden : r.den ∣ D := by
    rw [hr']
    exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (hA.den _ (lc_mem hpa)) dvd_rfl)
  have hr : |r| ≤ 2^(k+τ) := by
    rw [hr', abs_mul, pow_add]
    exact mul_le_mul ((le_mass (lc_mem hpa)).trans hA.norm) (abs_sized ht.inv)
      (abs_nonneg _) (by positivity)
  have hi : deg a - deg b ≤ n := by omega
  have hrow : Bound (D*e) (k+τ+1+n+l) a :=
    hA.mono ((dvd_mul_right _ _).trans (dvd_mul_right _ _)) (by omega)
  refine ⟨D*e,Nat.mul_pos hD he,?_,?_⟩
  · apply le_trans _ (Nat.pow_le_pow_right (by decide) (show k+τ+l ≤ _ by omega))
    rw [pow_add]
    exact Nat.mul_le_mul hD' he'
  · rcases hc with rfl | rfl
    · exact hrow.sub ((shifted (scaled hB hr hden) hi).mono dvd_rfl (by omega))
    · have hsingleton : Bound D (k+τ+1) [r] :=
        ⟨by simp, by simpa [mass] using hr.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
          (Nat.le_succ _)), (Bound.nil D k).den.cons hden⟩
      exact hrow.sub ((shifted hsingleton hi).mul hB)

/-- Structural description of both forms of the long-division loop.
Each iteration performs the coefficient update and decreases the degree. -/
inductive Rows (a b : List ℚ) : ℕ → List ℚ → Prop
  | first : Rows a b 0 a
  | next {j : ℕ} {p q : List ℚ} (h : Rows a b j p) (hp : lc p ≠ 0)
      (hc : Cancel p b q) (hlt : (poly q).degree < (poly p).degree) :
      Rows a b (j+1) q

def rowCost (n τ j : ℕ) :=
  inputCost n τ + j*(τ + 1 + n + inputCost n τ + 1)

theorem Rows.bound {j : ℕ} (h : Rows a b j c) (ha : a.length ≤ n) (hb : b.length ≤ n)
    (ca : ∀ y ∈ a, Sized τ y) (cb : ∀ y ∈ b, Sized τ y) (hne : lc b ≠ 0) :
    Row (rowCost n τ j) c ∧ j ≤ n + 1 ∧ (lc c ≠ 0 → deg c + j ≤ n) := by
  induction h with
  | first =>
    exact ⟨by simpa [rowCost] using input ha ca, Nat.zero_le _,
      fun _ => (deg_le_length a).trans ha⟩
  | @next j p q _ hp hc hlt ih =>
    have hdeg := ih.2.2 hp
    have hu := cancel_row ih.1 (input hb cb) hp (cb _ (lc_mem hne))
      (show deg p ≤ n by omega) hc
    refine ⟨hu.mono (by unfold rowCost; rw [Nat.succ_mul]; omega), by omega, ?_⟩
    intro hq
    have := natDegree_lt_natDegree ((lc_ne_zero_iff q).mp hq) hlt
    rw [deg_eq] at hdeg ⊢
    omega

def divisionBits (n τ : ℕ) := rowCost n τ (n+1) + rowCost n τ (n+1) + 1

theorem Rows.bits {j : ℕ} (h : Rows a b j c) (ha : a.length ≤ n) (hb : b.length ≤ n)
    (ca : ∀ y ∈ a, Sized τ y) (cb : ∀ y ∈ b, Sized τ y) (hne : lc b ≠ 0) :
    ∀ y ∈ c, Sized (divisionBits n τ) y := by
  obtain ⟨hr,hj,_⟩ := h.bound ha hb ca cb hne
  exact (hr.mono (show rowCost n τ j ≤ rowCost n τ (n+1) by unfold rowCost; gcongr)).bits

end PlanarHgas.DenseRat.LongDivision
