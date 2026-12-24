import PlanarHgas.LatticeStep
import PlanarHgas.RatSize

/-!
# Bit lengths for rational orthogonalization

Polarization recovers a common denominator for an entire projected vector.
The difference of three integral Gram determinants equals twice the prefix
Gram determinant times the desired coordinate. The same denominator works
at every intermediate projection along a fixed prefix.
-/

namespace PlanarHgas.Lattice

open Subdivision

variable {m b n : ℕ} {p xs : List (Vec m)} {v w : Vec m}

theorem residual_add (p : List (Vec m)) (v w : Vec m) :
    residual p (v + w) = residual p v + residual p w := by
  induction p using gram.induct generalizing v w with
  | case1 => simp
  | case2 x xs ih =>
    rw [residual_cons, proj_add, residual_cons, residual_cons]
    simpa using ih (proj x v) (proj x w)

theorem residual_sq_le (p : List (Vec m)) (v : Vec m) : sqLen (residual p v) ≤ sqLen v := by
  induction p using gram.induct generalizing v with
  | case1 => simp
  | case2 x xs ih =>
    rw [residual_cons]
    exact le_trans (by simpa using ih (proj x v)) (proj_le x v)

private theorem residual_orth (p : List (Vec m)) (v w : Vec m)
    (hp : ∀ x ∈ p, dot x w = 0) (hv : dot v w = 0) : dot (residual p v) w = 0 := by
  induction p using gram.induct generalizing v with
  | case1 => simpa
  | case2 x xs ih =>
    have hx := hp x List.mem_cons_self
    have he (u : Vec m) (hu : dot u w = 0) : dot (proj x u) w = 0 := by
      rw [proj, sub_dot, smul_dot, hx, hu, mul_zero, sub_zero]
    have ht : ∀ u ∈ xs.map (proj x), dot u w = 0 := by
      intro u hu
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
      exact he y (hp _ (List.mem_cons_of_mem _ hy))
    rw [residual_cons]
    simpa using ih (proj x v) (by simpa using ht) (he _ hv)

theorem residual_dot (p : List (Vec m)) (v w : Vec m) :
    dot (residual p v) (residual p w) = dot (residual p v) w := by
  induction p using gram.induct generalizing v w with
  | case1 => simp
  | case2 x xs ih =>
    have he (a : Vec m) : dot (proj x a) x = 0 := by rw [dot_comm, dot_proj]
    have hx := residual_orth (xs.map (proj x)) (proj x v) x
      (by simpa using fun a (_ : a ∈ xs) => he a) (he v)
    rw [residual_cons, residual_cons]
    have ht : dot (residual (xs.map (proj x)) (proj x v))
        (residual (xs.map (proj x)) (proj x w)) =
        dot (residual (xs.map (proj x)) (proj x v)) (proj x w) := by
      simpa using ih (proj x v) (proj x w)
    rw [ht, show proj x w = w - mu x w • x from rfl, dot_sub, dot_smul, hx, mul_zero, sub_zero]

theorem gram_snoc (xs : List (Vec m)) (v : Vec m) :
    gram (xs ++ [v]) = gram xs * sqLen (residual xs v) := by
  rw [gram_append, List.map_singleton, gram_cons, List.map_nil, gram, mul_one]

private theorem integral_plus (hv : Integral v) (hw : Integral w) : Integral (v+w) := by
  intro i
  obtain ⟨a,ha⟩ := hv i
  obtain ⟨b,hb⟩ := hw i
  exact ⟨a+b, by simp [ha,hb]⟩

private theorem scaled_norm_int (hi : ∀ x ∈ p, Integral x) (hv : Integral v) :
    ∃ a : ℤ, gram p * sqLen (residual p v) = (a:ℚ) := by
  rw [← gram_snoc]
  apply gram_integral
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hi _ hx
  · rwa [List.mem_singleton.mp hx]

theorem scaled_dot_int (hi : ∀ x ∈ p, Integral x) (hv : Integral v) (hw : Integral w) :
    ∃ a : ℤ, (2 * gram p) * dot (residual p v) w = (a:ℚ) := by
  obtain ⟨a,ha⟩ := scaled_norm_int hi (integral_plus hv hw)
  obtain ⟨b,hb⟩ := scaled_norm_int hi hv
  obtain ⟨c,hc⟩ := scaled_norm_int hi hw
  refine ⟨a-b-c, ?_⟩
  rw [Int.cast_sub, Int.cast_sub, ← ha, ← hb, ← hc, residual_add, ← residual_dot p v w]
  simp only [sqLen, dot_add, dot_comm (residual p v + residual p w),
    dot_comm (residual p w) (residual p v)]
  ring

theorem residual_common_den (hi : ∀ x ∈ p, Integral x) (hv : Integral v) (i : Fin m) :
    ∃ a : ℤ, (2 * gram p) * residual p v i = (a:ℚ) := by
  let e : Vec m := fun j => if i = j then 1 else 0
  have he : Integral e := by
    intro j
    exact ⟨if i = j then 1 else 0, by simp [e]⟩
  simpa [dot,e] using scaled_dot_int hi hv he

theorem coord_abs (h : sqLen v ≤ (2:ℚ)^b) (i : Fin m) : |v i| ≤ (2:ℚ)^b := by
  have he : v i * v i ≤ sqLen v :=
    Finset.single_le_sum (f := fun j => v j * v j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hb : (1:ℚ) ≤ 2^b := one_le_pow₀ (by norm_num)
  have hs : (v i)^2 ≤ ((2:ℚ)^b)^2 := by
    rw [sq, sq]
    exact he.trans (h.trans (le_mul_of_one_le_left (zero_le_one.trans hb) hb))
  simpa using sq_le_sq.mp hs

theorem int_bits_of_abs {k : ℕ} {z : ℤ} (hz : |(z:ℚ)| ≤ (2:ℚ)^k) :
    z.natAbs.size ≤ k + 1 := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hz
  apply Nat.size_le.mpr
  exact (show z.natAbs ≤ 2^k by exact_mod_cast hz).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))

def residualBits (n b : ℕ) := b*n + 1 + b + 1

/-- Both the numerator and the denominator are bounded linearly in the
number of projected vectors times the input bit budget. -/
theorem residual_bits (hi : ∀ x ∈ p, Integral x) (hg : 0 < gram p)
    (hb : ∀ x ∈ p, sqLen x ≤ (2:ℚ)^b) (hv : Integral v)
    (hu : sqLen v ≤ (2:ℚ)^b) (i : Fin m) :
    Sized (residualBits p.length b) (residual p v i) := by
  obtain ⟨d, hd⟩ := gram_integral hi
  obtain ⟨a, ha⟩ := residual_common_den hi hv i
  have hD : ((2*d : ℤ):ℚ) = 2 * gram p := by rw [hd]; push_cast; rfl
  have hpos : 0 < ((2*d : ℤ):ℚ) := by rw [hD]; positivity
  have hd' : |((2*d : ℤ):ℚ)| ≤ (2:ℚ)^(b*p.length+1) := by
    rw [abs_of_pos hpos, hD, pow_succ', pow_mul]
    exact mul_le_mul_of_nonneg_left (gram_bound (one_le_pow₀ (by norm_num)) hb) (by norm_num)
  have ha' : |(a:ℚ)| ≤ (2:ℚ)^(b*p.length+1+b) := by
    rw [← ha, ← hD, abs_mul, pow_add]
    exact mul_le_mul hd' (coord_abs ((residual_sq_le p v).trans hu) i)
      (abs_nonneg _) (by positivity)
  have he : residual p v i = (a:ℚ) / ((2*d:ℤ):ℚ) := by
    rw [eq_div_iff hpos.ne', hD, mul_comm, ha]
  rw [he]
  exact Sized.of_frac (by exact_mod_cast hpos.ne') (int_bits_of_abs ha')
    ((int_bits_of_abs hd').trans (by unfold residualBits; omega))

/-- A split of the original list specifies one of the intermediate
projections computed by the recursive algorithm. -/
theorem prefix_residual_bits (hi : ∀ x ∈ p ++ xs, Integral x)
    (hg : 0 < gram (p ++ xs)) (hb : ∀ x ∈ p ++ xs, sqLen x ≤ (2:ℚ)^b)
    (hv : v ∈ xs) (i : Fin m) :
    Sized (residualBits (p.length + xs.length) b) (residual p v i) := by
  rw [gram_append] at hg
  have hp := pos_of_mul_pos_left hg (gram_nonneg _)
  exact (residual_bits (fun _ h => hi _ (List.mem_append_left _ h)) hp
    (fun _ h => hb _ (List.mem_append_left _ h))
    (hi _ (List.mem_append_right _ hv)) (hb _ (List.mem_append_right _ hv)) i).mono
    (by unfold residualBits; gcongr; omega)

end PlanarHgas.Lattice
