import PlanarHgas.RayJets
import PlanarHgas.Lyapunov

/-! Four oriented affine charts cover the unit circle for both parities
of the degree. On overlaps an upper bound is preserved by positive scaling. -/

namespace PlanarHgas.RayTest
open Filter Topology Real

variable {P Q : Component} {d : ℕ}

def H (P Q : Component) (x y : ℝ) := x * P x y + y * Q x y

def K (P Q : Component) (x y : ℝ) := x * Q x y - y * P x y

def flip (P : Component) : Component := fun x y => P y x

def Face (P Q : Component) (s : ℝ) : Prop :=
  ∀ a, LocalBound (fun t => H P Q s (s*t)) (fun t => K P Q s (s*t)) a

def Faces (P Q : Component) : Prop := Face P Q 1 ∧ Face P Q (-1)

variable (hP : ∀ r x y : ℝ, P (r*x) (r*y) = r ^ d * P x y)
  (hQ : ∀ r x y : ℝ, Q (r*x) (r*y) = r ^ d * Q x y)

include hP hQ

theorem H_scale (r x y : ℝ) : H P Q (r*x) (r*y) = r^(d+1) * H P Q x y := by
  rw [H,H,hP,hQ,pow_succ]
  ring

theorem K_scale (r x y : ℝ) : K P Q (r*x) (r*y) = r^(d+1) * K P Q x y := by
  rw [K,K,hP,hQ,pow_succ]
  ring

private theorem scale_iff {r : ℝ} (hr : 0 < r) (x y C : ℝ) :
    H P Q (r*x) (r*y) ≤ C * |K P Q (r*x) (r*y)| ↔ H P Q x y ≤ C * |K P Q x y| := by
  rw [H_scale hP hQ, K_scale hP hQ, abs_mul, abs_of_pos (pow_pos hr _),
    mul_left_comm C, mul_le_mul_iff_right₀ (pow_pos hr _)]

private theorem face_of_circle (h : circleBound P Q) {s : ℝ} (hs : s ≠ 0) : Face P Q s := by
  obtain ⟨C,hC,hb⟩ := h
  intro a
  refine ⟨C,hC,Eventually.of_forall fun t => ?_⟩
  have hpos : 0 < s^2 + (s*t)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg _)
  let r := (√(s^2 + (s*t)^2))⁻¹
  have hr : 0 < r := inv_pos.mpr (sqrt_pos.mpr hpos)
  apply (scale_iff hP hQ hr s (s*t) C).mp
  apply hb
  rw [mul_pow, mul_pow, ← mul_add]
  unfold r
  rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private theorem faces_of_circle (h : circleBound P Q) : Faces P Q :=
  ⟨face_of_circle hP hQ h one_ne_zero, face_of_circle hP hQ h (neg_ne_zero.mpr one_ne_zero)⟩

private theorem local_chart (hf : Faces P Q) {x y : ℝ → ℝ} {a : ℝ}
    (hx : ContinuousAt x a) (hy : ContinuousAt y a) (hne : x a ≠ 0) :
    LocalBound (fun t => H P Q (x t) (y t)) (fun t => K P Q (x t) (y t)) a := by
  have hs : ∃ s : ℝ, s*s = 1 ∧ 0 < s * x a ∧ Face P Q s := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨-1,by norm_num,by simpa using h,hf.2⟩
    · exact ⟨1,one_mul _,by simpa using h,hf.1⟩
  obtain ⟨s,hs,hpos,hf⟩ := hs
  obtain ⟨C,hC,hb⟩ := hf (y a / x a)
  have ht : Tendsto (fun t => y t / x t) (𝓝 a) (𝓝 (y a / x a)) := hy.div hx hne
  have hsc : ContinuousAt (fun t => s * x t) a := continuousAt_const.mul hx
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually hb, continuousAt_const.eventually_lt hsc hpos]
    with t hbt hst
  have he : s*x t*s = x t := by rw [mul_right_comm, hs, one_mul]
  have hx' : x t ≠ 0 := fun h => by simp [h] at hst
  have h := (scale_iff hP hQ hst s (s*(y t/x t)) C).mpr hbt
  rw [← mul_assoc (s*x t) s, he, mul_div_cancel₀ _ hx'] at h
  exact h

private theorem flip_faces (h : circleBound P Q) : Faces (flip Q) (flip P) := by
  apply faces_of_circle (P := flip Q) (Q := flip P) (d := d)
    (fun r x y => hQ r y x) (fun r x y => hP r y x)
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C,hC,fun x y hxy => ?_⟩
  unfold flip
  rw [add_comm,abs_sub_comm]
  exact hb y x ((add_comm _ _).trans hxy)

theorem circleBound_iff_faces : circleBound P Q ↔ Faces P Q ∧ Faces (flip Q) (flip P) := by
  refine ⟨fun h => ⟨faces_of_circle hP hQ h, flip_faces hP hQ h⟩, ?_⟩
  rintro ⟨hf,hg⟩
  rw [circleBound_iff]
  apply periodic_bound (periodic_radial P Q) (periodic_angular P Q)
  intro a
  by_cases hc : cos a = 0
  · have hs : sin a ≠ 0 := fun h => by simpa [h,hc] using cos_sq_add_sin_sq a
    obtain ⟨C,hC,hb⟩ := local_chart (P := flip Q) (Q := flip P) (d := d)
      (fun r x y => hQ r y x) (fun r x y => hP r y x) hg
      continuous_sin.continuousAt continuous_cos.continuousAt hs
    refine ⟨C,hC,?_⟩
    filter_upwards [hb] with t ht
    rw [radial,angular,add_comm,abs_sub_comm]
    exact ht
  · exact local_chart hP hQ hf continuous_cos.continuousAt continuous_sin.continuousAt hc

end PlanarHgas.RayTest
