import PlanarHgas.DenseRoot
import Mathlib.Data.Rat.Lemmas

/-!
# Heights for pairs of dense rational polynomials

The two lists in a complex polynomial or rational quotient share a common
denominator. Keeping this denominator through each product makes the bit
bound additive. The sum of the absolute coefficients bounds every slot.
-/

namespace PlanarHgas.DenseRat.Height

def mass : List ℚ → ℚ
  | [] => 0
  | x :: xs => |x| + mass xs

theorem mass_nonneg (a : List ℚ) : 0 ≤ mass a := by
  induction a with
  | nil => exact le_rfl
  | cons x a ih => exact add_nonneg (abs_nonneg x) ih

theorem le_mass {a : List ℚ} {x : ℚ} (h : x ∈ a) : |x| ≤ mass a := by
  induction a with
  | nil => simp at h
  | cons y a ih =>
    rw [mass]
    rcases List.mem_cons.mp h with rfl | ht
    · exact le_add_of_nonneg_right (mass_nonneg _)
    · exact (ih ht).trans (le_add_of_nonneg_left (abs_nonneg _))

private theorem mass_add (a b : List ℚ) : mass (add a b) ≤ mass a + mass b := by
  induction a generalizing b with
  | nil => simp [add, mass]
  | cons x a ih =>
    cases b with
    | nil => simp [add, mass]
    | cons y b =>
      rw [add, mass, mass, mass, add_add_add_comm |x|]
      exact add_le_add (abs_add_le x y) (ih b)

private theorem mass_scale (c : ℚ) (a : List ℚ) : mass (scale c a) = |c| * mass a := by
  induction a with
  | nil => simp [mass, scale]
  | cons x a ih =>
    change mass (c * x :: scale c a) = _
    rw [mass, abs_mul, ih, mass, mul_add]

private theorem mass_mul (a b : List ℚ) : mass (mul a b) ≤ mass a * mass b := by
  induction a with
  | nil => simp [mass, mul]
  | cons x a ih =>
    rw [mul]
    apply (mass_add _ _).trans
    rw [mass_scale, mass, abs_zero, zero_add, mass, add_mul]
    exact add_le_add le_rfl ih

private theorem length_add (a b : List ℚ) : (add a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [add]
  | cons x a ih =>
    cases b with
    | nil => simp [add]
    | cons y b => rw [add, List.length_cons, ih, List.length_cons, List.length_cons]; omega

private theorem length_mul (a b : List ℚ) : (mul a b).length ≤ a.length + b.length := by
  induction a with
  | nil => simp [mul]
  | cons x a ih =>
    rw [mul, length_add, scale, List.length_map, List.length_cons, List.length_cons]
    omega

def Clears (d : ℕ) (a : List ℚ) : Prop := ∀ x ∈ a, x.den ∣ d

variable {d e k l : ℕ} {x y : ℚ} {a b : List ℚ} {p q : Fraction}

theorem Clears.cons (h : Clears d a) (hx : x.den ∣ d) : Clears d (x :: a) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hx
  · exact h t ht

theorem Clears.tail (h : Clears d (x :: a)) : Clears d a :=
  fun _ ht => h _ (List.mem_cons_of_mem _ ht)

theorem Clears.add (ha : Clears d a) (hb : Clears d b) : Clears d (add a b) := by
  induction a generalizing b with
  | nil => exact hb
  | cons x a ih =>
    cases b with
    | nil => exact ha
    | cons y b =>
      rw [DenseRat.add]
      exact (ih ha.tail hb.tail).cons ((Rat.add_den_dvd_lcm x y).trans
        (Nat.lcm_dvd (ha x List.mem_cons_self) (hb y List.mem_cons_self)))

theorem Clears.scale (ha : Clears d a) (hx : x.den ∣ e) : Clears (e * d) (scale x a) := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  exact (Rat.mul_den_dvd x t).trans (Nat.mul_dvd_mul hx (ha t ht))

theorem Clears.mul (ha : Clears d a) (hb : Clears e b) : Clears (d * e) (mul a b) := by
  induction a with
  | nil => simp [DenseRat.mul, Clears]
  | cons x a ih =>
    rw [DenseRat.mul]
    exact (hb.scale (ha x List.mem_cons_self)).add ((ih ha.tail).cons (by simp))

/-- Slot count, coefficient mass, and a shared integer denominator. -/
structure Bound (d k : ℕ) (a : List ℚ) : Prop where
  len : a.length ≤ k
  norm : mass a ≤ 2 ^ k
  den : Clears d a

/-- The two lists have at most k coefficients each. Both masses and a
single positive clearing multiplier are at most 2^k. -/
def PairBound (k : ℕ) (p : Fraction) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ 2 ^ k ∧ Bound d k p.1 ∧ Bound d k p.2

/-- Bounds on a scalar before it is included in a coefficient list. -/
structure Small (k : ℕ) (x : ℚ) : Prop where
  norm : |x| ≤ 2 ^ k
  den : x.den ≤ 2 ^ k

theorem Small.mono (hx : Small k x) (h : k ≤ l) : Small l x :=
  ⟨hx.norm.trans (pow_le_pow_right₀ (by norm_num) h),
   hx.den.trans (Nat.pow_le_pow_right (by decide) h)⟩

theorem Small.mul (hx : Small k x) (hy : Small l y) : Small (k + l) (x * y) := by
  constructor
  · rw [abs_mul, pow_add]
    exact mul_le_mul hx.norm hy.norm (abs_nonneg _) (by positivity)
  · rw [pow_add]
    exact (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.mul_den_dvd x y)).trans
      (Nat.mul_le_mul hx.den hy.den)

theorem Small.sub (hx : Small k x) (hy : Small l y) : Small (k + l + 1) (x - y) := by
  constructor
  · apply (abs_sub _ _).trans
    rw [pow_succ, mul_two]
    exact add_le_add (hx.mono (Nat.le_add_right k l)).norm (hy.mono (Nat.le_add_left l k)).norm
  · refine (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)).trans ?_
    rw [pow_succ, pow_add]
    exact (Nat.mul_le_mul hx.den hy.den).trans (Nat.le_mul_of_pos_right _ (by decide))

theorem Bound.mono (ha : Bound d k a) (hd : d ∣ e) (hk : k ≤ l) : Bound e l a :=
  ⟨ha.len.trans hk, ha.norm.trans (pow_le_pow_right₀ (by norm_num) hk),
    fun x hx => (ha.den _ hx).trans hd⟩

theorem Bound.nil (d k : ℕ) : Bound d k [] :=
  ⟨Nat.zero_le _, by rw [mass]; positivity, by simp [Clears]⟩

theorem Bound.add (ha : Bound d k a) (hb : Bound d k b) : Bound d (k + 1) (add a b) := by
  refine ⟨?_, ?_, ha.den.add hb.den⟩
  · rw [length_add]
    exact (max_le ha.len hb.len).trans (Nat.le_succ _)
  · rw [pow_succ, mul_two]
    exact (mass_add _ _).trans (add_le_add ha.norm hb.norm)

theorem Bound.neg (ha : Bound d k a) : Bound d k (neg a) := by
  refine ⟨by simpa [DenseRat.neg, scale] using ha.len, ?_, ?_⟩
  · simpa [DenseRat.neg, mass_scale] using ha.norm
  · simpa [DenseRat.neg] using ha.den.scale (x := -1) (e := 1) (by simp)

theorem Bound.sub (ha : Bound d k a) (hb : Bound d k b) : Bound d (k + 1) (sub a b) :=
  ha.add hb.neg

theorem Bound.mul (ha : Bound d k a) (hb : Bound e l b) : Bound (d * e) (k + l) (mul a b) := by
  refine ⟨(length_mul _ _).trans (Nat.add_le_add ha.len hb.len), ?_, ha.den.mul hb.den⟩
  rw [pow_add]
  exact (mass_mul _ _).trans (mul_le_mul ha.norm hb.norm (mass_nonneg _) (by positivity))

theorem PairBound.mono (hp : PairBound k p) (h : k ≤ l) : PairBound l p := by
  obtain ⟨d, hd, hb, ha, hc⟩ := hp
  exact ⟨d, hd, hb.trans (Nat.pow_le_pow_right (by decide) h),
    ha.mono dvd_rfl h, hc.mono dvd_rfl h⟩

theorem PairBound.weighted (hp : PairBound k p) (hx : Small l x) :
    PairBound (l + k) (weighted x p) := by
  obtain ⟨d, hd, hb, ha, hc⟩ := hp
  refine ⟨x.den * d, Nat.mul_pos x.den_pos hd, by rw [pow_add]; exact Nat.mul_le_mul hx.den hb,
    ⟨?_, ?_, ha.den.scale dvd_rfl⟩, hc.mono (dvd_mul_left _ _) (Nat.le_add_left _ _)⟩
  · simp only [DenseRat.weighted, scale, List.length_map]
    exact ha.len.trans (Nat.le_add_left _ _)
  · change mass (scale x p.1) ≤ _
    rw [mass_scale, pow_add]
    exact mul_le_mul hx.norm ha.norm (mass_nonneg _) (by positivity)

theorem pair_den {a b : ℕ} (ha : a ≤ 2 ^ k) (hb : b ≤ 2 ^ l) :
    a * b ≤ 2 ^ (k + l + 1) := by
  rw [pow_succ, pow_add]
  exact (Nat.mul_le_mul ha hb).trans (Nat.le_mul_of_pos_right _ (by decide))

theorem PairBound.combine (hp : PairBound k p) (hq : PairBound l q) :
    PairBound (k + l + 1) (combine p q) := by
  obtain ⟨d, hd, hd', ha, hb⟩ := hp
  obtain ⟨e, he, he', hc, hf⟩ := hq
  exact ⟨d * e, Nat.mul_pos hd he, pair_den hd' he', (ha.mul hf).add (hb.mul hc),
    (hb.mul hf).mono dvd_rfl (Nat.le_succ _)⟩

theorem PairBound.plus (hp : PairBound k p) (hq : PairBound l q) :
    PairBound (k + l + 1) (Mobius.plus p q) := by
  obtain ⟨d, hd, hd', ha, hb⟩ := hp
  obtain ⟨e, he, he', hc, hf⟩ := hq
  refine ⟨d * e, Nat.mul_pos hd he, pair_den hd' he', ?_, ?_⟩
  · exact (ha.mono (dvd_mul_right _ _) (Nat.le_add_right _ _)).add
      (hc.mono (dvd_mul_left _ _) (Nat.le_add_left _ _))
  · exact (hb.mono (dvd_mul_right _ _) (Nat.le_add_right _ _)).add
      (hf.mono (dvd_mul_left _ _) (Nat.le_add_left _ _))

theorem PairBound.times (hp : PairBound k p) (hq : PairBound l q) :
    PairBound (k + l + 1) (Mobius.times p q) := by
  obtain ⟨d, hd, hd', ha, hb⟩ := hp
  obtain ⟨e, he, he', hc, hf⟩ := hq
  exact ⟨d * e, Nat.mul_pos hd he, pair_den hd' he', (ha.mul hc).sub (hb.mul hf),
    (ha.mul hf).add (hb.mul hc)⟩

end PlanarHgas.DenseRat.Height
