import PlanarHgas.DenseRoot

/-!
# From dense ALGSUM instances to integer rational integrals

A summand supplies a rational weight, an integer coefficient list, and two
rational endpoints. The reduction checks the labels by Sturm counting before
selecting a disk and constructing a Möbius kernel for each valid label.
An invalid label gives the fixed zero integral.
-/

namespace PlanarHgas.DenseRat

open Polynomial

/-- A summand is ordered as `(weight, coefficients, left, right)`. -/
abbrev Summand := ℚ × List ℤ × ℚ × ℚ

noncomputable def labelOf (t : Summand) : RootLabel :=
  ⟨intPoly t.2.1, t.2.2.1, t.2.2.2⟩

/-- Interpret the incoming lists in the mathematical ALGSUM problem. -/
noncomputable def algInput (offset : ℚ) (ts : List Summand) : AlgSum :=
  ⟨ts.length, offset, fun i => (ts.get i).1, fun i => labelOf (ts.get i)⟩

/-- The selected rational diameter must contain the represented root in its
interior and all other complex roots strictly outside its closed disk. -/
structure DiskSelectorSpec (select : List ℤ → ℚ → ℚ → ℚ × ℚ) : Prop where
  isolates : ∀ (a : List ℤ) (l r : ℚ) (x : ℝ), (RootLabel.mk (intPoly a) l r).represents x →
    let p := select a l r
    (p.1 : ℝ) < x ∧ x < (p.2 : ℝ) ∧ ∀ z : ℂ, ((intPoly a).map (algebraMap ℤ ℂ)).eval z = 0 →
      z ≠ (x : ℂ) → diskTest p.1 p.2 z < 0

theorem value_nil (b : ℚ) (x : ℝ) :
    (algInput b []).hasValue x ↔ x = (b : ℝ) := by
  constructor
  · rintro ⟨f, _, hx⟩
    simpa [algInput] using hx
  · rintro rfl
    exact ⟨fun _ => 0, fun i => Fin.elim0 i, by simp [algInput]⟩

theorem value_cons (b : ℚ) (t : Summand) (ts : List Summand) (x : ℝ) :
    (algInput b (t :: ts)).hasValue x ↔
      ∃ y z : ℝ, (labelOf t).represents y ∧ (algInput b ts).hasValue z ∧
        x = (t.1 : ℝ) * y + z := by
  constructor
  · rintro ⟨f, hf, hx⟩
    let g : Fin ts.length → ℝ := fun i => f i.succ
    refine ⟨f (0 : Fin (ts.length + 1)), (b : ℝ) + ∑ i : Fin ts.length, ((ts.get i).1 : ℝ) * g i,
      hf (0 : Fin (ts.length + 1)), ⟨g, fun i => hf i.succ, rfl⟩, ?_⟩
    change x = (b : ℝ) + ∑ i : Fin (ts.length + 1), (((t :: ts).get i).1 : ℝ) * f i at hx
    rw [Fin.sum_univ_succ, add_left_comm] at hx
    exact hx
  · rintro ⟨y,z,hy,⟨g,hg,hz⟩,hx⟩
    let f : Fin (ts.length + 1) → ℝ := Fin.cons y g
    refine ⟨f, ?_, ?_⟩
    · change ∀ j : Fin (ts.length + 1), (labelOf ((t :: ts).get j)).represents (f j)
      exact Fin.cases hy (fun j => hg j)
    · change x = (b : ℝ) + ∑ i : Fin (ts.length + 1), (((t :: ts).get i).1 : ℝ) * f i
      rw [Fin.sum_univ_succ, add_left_comm, hx, hz]
      rfl

private theorem bound_nil (b : ℚ) : (algInput b []).degreeBound = 2 := by
  simp [AlgSum.degreeBound, algInput]

private theorem bound_cons (b : ℚ) (t : Summand) (ts : List Summand) :
    (algInput b (t :: ts)).degreeBound =
      (2 * (intPoly t.2.1).natDegree + 4) + (algInput b ts).degreeBound := by
  change 2 + (∑ i : Fin (ts.length + 1),
    (2 * (labelOf ((t :: ts).get i)).poly.natDegree + 4)) = _
  rw [Fin.sum_univ_succ, add_left_comm]
  rfl

def checks : List Summand → Bool
  | [] => true
  | (_,a,l,r) :: ts => validLabel a l r && checks ts

theorem checks_iff (b : ℚ) (ts : List Summand) :
    checks ts = true ↔ ∃ x, (algInput b ts).hasValue x := by
  induction ts with
  | nil => simp [checks, value_nil]
  | cons t ts ih =>
    obtain ⟨c,a,l,r⟩ := t
    rw [checks, Bool.and_eq_true, validLabel_spec, ih]
    constructor
    · rintro ⟨⟨y, hy⟩, z, hz⟩
      exact ⟨_, (value_cons _ _ _ _).mpr ⟨y, z, hy, hz, rfl⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, z, hy, hz, _⟩ := (value_cons _ _ _ _).mp hx
      exact ⟨⟨y, hy⟩, z, hz⟩

def sumFraction (select : List ℤ → ℚ → ℚ → ℚ × ℚ) (b : ℚ) :
    List Summand → Fraction
  | [] => offsetFraction b
  | (c,a,l,r) :: ts =>
    let (u,v) := select a l r
    combine (weighted c (rootFraction a u v)) (sumFraction select b ts)

private theorem sumFraction_spec {select} (hs : DiskSelectorSpec select)
    (b : ℚ) (ts : List Summand) {x : ℝ} (hx : (algInput b ts).hasValue x) :
    Integrates (sumFraction select b ts) x (algInput b ts).degreeBound := by
  induction ts generalizing x with
  | nil =>
    rw [sumFraction, bound_nil, (value_nil _ _).mp hx]
    exact offsetFraction_spec b
  | cons t ts ih =>
    obtain ⟨c,a,l,r⟩ := t
    obtain ⟨y, z, hy, hz, he⟩ := (value_cons _ _ _ _).mp hx
    have h := hs.isolates a l r y hy
    rw [sumFraction, bound_cons, he]
    generalize select a l r = d at h ⊢
    cases d with
    | mk u v =>
      exact ((rootFraction_spec hy h.1 h.2.1 h.2.2).weighted c).combine (ih hz)

/-- One positive multiplier for all coefficients. Taking the least common
multiple avoids repeatedly accumulating the same endpoint denominators. -/
def commonLcm : List ℚ → ℕ
  | [] => 1
  | x :: xs => Nat.lcm x.den (commonLcm xs)

theorem commonLcm_pos (xs : List ℚ) : 0 < commonLcm xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih => exact Nat.lcm_pos x.den_pos ih

theorem dvd_commonLcm {xs : List ℚ} {x : ℚ} (hx : x ∈ xs) : x.den ∣ commonLcm xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [commonLcm]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.dvd_lcm_left _ _
    · exact (ih ht).trans (Nat.dvd_lcm_right _ _)

def integerPair (p : Fraction) : List ℤ × List ℤ :=
  let c := commonLcm (p.1 ++ p.2)
  (clear c p.1, clear c p.2)

private theorem integerPair_spec {p : Fraction} {x : ℝ} {n : ℕ} (h : Integrates p x n) :
    let q := pair (integerPair p)
    q.valid ∧ q.value = Real.pi * x ∧ q.D.natDegree ≤ n := by
  let c := commonLcm (p.1 ++ p.2)
  let q := pair (integerPair p)
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (commonLcm_pos _).ne'
  have ha : q.num = C (c : ℝ) * poly p.1 :=
    clear_eq _ (d := c) (fun _ ht => dvd_commonLcm (List.mem_append_left _ ht))
  have hd : q.den = C (c : ℝ) * poly p.2 :=
    clear_eq _ (d := c) (fun _ ht => dvd_commonLcm (List.mem_append_right _ ht))
  have hinj := FaithfulSMul.algebraMap_injective ℤ ℝ
  have hddeg : q.D.natDegree = (poly p.2).natDegree := by
    rw [← natDegree_map_eq_of_injective hinj]
    change q.den.natDegree = _
    rw [hd, natDegree_C_mul hc]
  refine ⟨⟨Or.inr ?_, ?_⟩, ?_, hddeg.trans_le h.bound⟩
  · rw [hddeg, ← natDegree_map_eq_of_injective hinj]
    change q.num.natDegree + 2 ≤ _
    rw [ha, natDegree_C_mul hc]
    exact h.gap
  · intro t
    rw [hd, eval_mul, eval_C]
    exact mul_ne_zero hc (h.pos t).ne'
  · change q.value = _
    simp only [IntegralInput.value, ha, hd, eval_mul, eval_C, mul_div_mul_left _ _ hc]
    exact h.value

/-- The sign changes because ALGSUM tests negativity and INTSIGN tests positivity. -/
def algIntegral (select : List ℤ → ℚ → ℚ → ℚ × ℚ) (offset : ℚ) (ts : List Summand) :
    List ℤ × List ℤ :=
  if checks ts then integerPair (weighted (-1) (sumFraction select offset ts))
  else integerPair (offsetFraction 0)

/-- The reduction handles malformed labels and empty lists. For a valid input
it realizes exactly `-π` times the represented sum. -/
theorem algIntegral_spec {select} (hs : DiskSelectorSpec select)
    (offset : ℚ) (ts : List Summand) :
    let q := pair (algIntegral select offset ts)
    let s := algInput offset ts
    q.valid ∧ (q.accepts ↔ s.accepts) ∧ (∀ x, s.hasValue x → q.value = -Real.pi * x) ∧
      q.D.natDegree ≤ s.degreeBound := by
  dsimp only [algIntegral]
  split
  · rename_i h
    obtain ⟨x,hx⟩ := (checks_iff offset ts).mp h
    obtain ⟨hv,he,hd⟩ := integerPair_spec ((sumFraction_spec hs offset ts hx).weighted (-1))
    rw [Rat.cast_neg, Rat.cast_one, neg_one_mul, mul_neg, ← neg_mul] at he
    refine ⟨hv, ?_, fun y hy => ?_, hd⟩
    · rw [IntegralInput.accepts, and_iff_right hv, he, AlgSum.accepts_iff hx]
      exact ⟨fun h => neg_of_mul_pos_right h (neg_nonpos.mpr Real.pi_pos.le),
        fun h => mul_pos_of_neg_of_neg (neg_lt_zero.mpr Real.pi_pos) h⟩
    · rw [← AlgSum.unique hx hy]
      exact he
  · rename_i h
    have hn := mt (checks_iff offset ts).mpr h
    obtain ⟨hv,he,hd⟩ := integerPair_spec (offsetFraction_spec 0)
    rw [Rat.cast_zero, mul_zero] at he
    refine ⟨hv, ?_, fun x hx => False.elim (hn ⟨x, hx⟩), hd.trans (Nat.le_add_right _ _)⟩
    rw [IntegralInput.accepts, and_iff_right hv, he, iff_of_false (lt_irrefl _)]
    rintro ⟨x, _, hx⟩
    exact hn ⟨x, hx⟩

end PlanarHgas.DenseRat
