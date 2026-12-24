import PlanarHgas.QuasiDecisions
import PlanarHgas.IntegerField
import PlanarHgas.FixedDegree

/-! Pullbacks of the rotating integer witnesses and the fixed-degree
majority family to arbitrary odd weights. -/
namespace PlanarHgas.Quasi
open Real

variable {p q d : ℕ} {P Q : Component}

theorem dense_weight (d : ℕ) (a : Fin (d+1) → ℝ) : Homogeneous d (dense d a) := by
  unfold dense Homogeneous
  exact Weight.sum (p := 1) (q := 1) (k := d) Finset.univ (fun i => d - i.val) (fun i => i.val) a
    (fun i _ => by rw [one_mul, one_mul, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)])

theorem algsum_to_quasi (hp : Odd p) (hq : Odd q) {a : AlgSum} {x : ℝ} (ha : a.hasValue x) :
    ∃ (d : ℕ) (_ : Odd d) (_ : d ≤ a.degreeBound + 1) (f g : Fin (d+1) → ℤ),
      let δ := p * q * (d + 1) - (p + q)
      let U := pullback₁ p q (dense d (fun i => (f i : ℝ)))
      let V := pullback₂ p q (dense d (fun i => (g i : ℝ)))
      Weight p q ↑(p + δ) U ∧ Weight p q ↑(q + δ) V ∧
        Rotating p q U V ∧ (GAS (field U V) ↔ a.accepts) := by
  obtain ⟨d,hd,hb,f,g,hr,_,hg,_⟩ := algsum_to_bounded_field ha
  obtain ⟨_,hU,hV,B,h₁,h₂⟩ := pullback hp.pos hq.pos hd.pos
    (dense_weight d (fun i => (f i : ℝ))) (dense_weight d (fun i => (g i : ℝ)))
  have hrot := (B.angular_ne_iff hp hq).mpr (by rw [h₁,h₂]; exact hr)
  have he := (B.rotating_odd_gas hp hq hd.pos hU hV hrot).2
  rw [h₁,h₂] at he
  exact ⟨d,hd,hb,f,g,hU,hV,hrot,he.trans hg⟩

private theorem raised_weight (k : ℕ) (a b : ℝ) :
    Homogeneous (2*k+1) (fun x y => gasFactor k x y * (a * x + b * y)) := by
  have h : Homogeneous 1 (fun x y => a * x + b * y) := by
    have h₁ := Weight.monomial (p := 1) (q := 1) (k := 1) a 1 0 (by decide)
    have h₂ := Weight.monomial (p := 1) (q := 1) (k := 1) b 0 1 (by decide)
    simpa [Homogeneous] using h₁.add h₂
  by_cases hk : k = 0
  · simpa [hk,gasFactor] using h
  have hx := Weight.times h (2*k) 0 1
  have hy := Weight.times h 0 (2*k) 1
  simp only [one_mul,mul_zero,zero_add,add_zero] at hx hy
  simpa [Homogeneous,gasFactor,hk,add_mul] using hx.add hy

private theorem family_axes (k : ℕ) (a b e : ℝ) (hb : 0 < b)
    (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1)
    (hz : x * (gasFactor k x y * (x - e * y)) -
      y * (gasFactor k x y * (-a * x + b * y)) = 0) : x ≠ 0 ∧ y ≠ 0 := by
  have hg : 0 < gasFactor k x y := by
    obtain ⟨t,rfl,rfl⟩ := unit_coordinates h
    exact gasFactor_pos k t
  constructor
  · rintro rfl
    have hy : y ≠ 0 := by intro hn; simp [hn] at h
    simp [hy,hb.ne',hg.ne'] at hz
  · rintro rfl
    have hx : x ≠ 0 := by intro hn; simp [hn] at h
    simp [hx,hg.ne'] at hz

theorem majority_quasi (hp : Odd p) (hq : Odd q) (d : ℕ) {n : ℕ} {w : ℕ → ℕ}
    (hn : 0 < n) (hw : ∀ i ∈ Finset.Icc 1 n, w i ≤ 1) :
    let k := n.log2 + 1
    let a : ℝ := Counting.a n k w
    let b : ℝ := Counting.b n k ((n + 1)/2) w
    let e : ℝ := Counting.e n k
    let U := pullback₁ p q (fun x y => gasFactor d x y * (-a * x + b * y))
    let V := pullback₂ p q (fun x y => gasFactor d x y * (x - e * y))
    let δ := p * q * (2*d + 1 + 1) - (p + q)
    Weight p q ↑(p + δ) U ∧ Weight p q ↑(q + δ) V ∧
      (GAS (field U V) ↔ n ≤ 2 * ∑ i ∈ Finset.Icc 1 n, w i) := by
  intro k a b e U V δ
  have hb : 0 < b := by
    apply Nat.cast_pos.mpr
    have h := Counting.b_odd hn (show 0 < k by unfold k; omega) ((n + 1)/2) w
    omega
  have hV : Homogeneous (2*d+1) (fun x y => gasFactor d x y * (x - e * y)) := by
    simpa [sub_eq_add_neg] using raised_weight d 1 (-e)
  obtain ⟨_,hu,hv,B,h₁,h₂⟩ := pullback hp.pos hq.pos (by omega : 0 < 2*d+1)
    (raised_weight d (-a) b) hV
  have haxes : ∀ x y, x ^ 2 + y ^ 2 = 1 → B.Kcirc x y = 0 → x ≠ 0 ∧ y ≠ 0 := by
    unfold Reduction.Kcirc
    rw [h₁,h₂]
    exact family_axes d a b e hb
  have he := B.odd_gas hp hq (by omega) hu hv haxes
  rw [h₁,h₂] at he
  exact ⟨hu,hv,he.trans (majority_gas d hn hw)⟩

end PlanarHgas.Quasi
