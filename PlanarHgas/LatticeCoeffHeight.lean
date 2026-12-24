import PlanarHgas.LatticeHeight

/-!
# Integer coefficient bounds for nearest-plane rounding

At the recursive call indexed by a prefix `p`, the pivot is the residual
of the next vector along `p`. The prefix Gram determinants bound its
squared length away from zero. The bit length of a new coefficient grows
by an additive amount over the largest coefficient in the tail.
-/

namespace PlanarHgas.Lattice

variable {m b n k : ℕ} {p xs : List (Vec m)} {x v w : Vec m} {ks : List ℤ}

/-- Lower bound on the pivot at an arbitrary prefix of independent vectors. -/
theorem pivot_lower (hi : ∀ y ∈ p ++ [x], Integral y)
    (hg : 0 < gram (p ++ [x])) (hb : ∀ y ∈ p, sqLen y ≤ (2:ℚ)^b)
    (hn : p.length ≤ n) :
    1 ≤ (2:ℚ)^(b*n) * sqLen (residual p x) := by
  have hp := gram_ge_one hi hg
  rw [gram_snoc] at hp
  apply hp.trans
  rw [pow_mul]
  have he : (1:ℚ) ≤ 2^b := one_le_pow₀ (by norm_num)
  exact mul_le_mul_of_nonneg_right ((gram_bound he hb).trans (pow_le_pow_right₀ he hn))
    (sqLen_nonneg _)

private theorem sum_abs_le_pow {a c : ℚ} (ha : |a| ≤ 2^k) (hc : |c| ≤ 2^k) :
    |a+c| ≤ 2^(k+1) := by
  rw [pow_succ, mul_two]
  exact (abs_add_le _ _).trans (add_le_add ha hc)

theorem combine_abs (ha : ∀ z ∈ ks, |(z:ℚ)| ≤ 2^k)
    (hb : ∀ y ∈ xs, sqLen y ≤ (2:ℚ)^b) (i : Fin m) :
    |combine ks xs i| ≤ 2^(k+b+xs.length) := by
  induction xs generalizing ks with
  | nil => cases ks <;> simp [combine]
  | cons y ys ih =>
    cases ks with
    | nil => simp [combine]
    | cons z zs =>
      have ht := ih (ks := zs) (fun _ h => ha _ (List.mem_cons_of_mem z h))
        (fun _ h => hb _ (List.mem_cons_of_mem y h))
      rw [combine, Pi.add_apply, List.length_cons, ← Nat.add_assoc]
      refine sum_abs_le_pow ?_ ht
      rw [← Int.cast_smul_eq_zsmul ℚ, Pi.smul_apply, smul_eq_mul, abs_mul,
        pow_add, pow_add]
      exact (mul_le_mul (ha z List.mem_cons_self) (coord_abs (hb _ List.mem_cons_self) i)
        (abs_nonneg _) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

private theorem remainder_abs (ha : ∀ z ∈ ks, |(z:ℚ)| ≤ 2^k)
    (hb : ∀ y ∈ xs, sqLen y ≤ (2:ℚ)^b) (hv : sqLen v ≤ (2:ℚ)^b)
    (hn : xs.length ≤ n) (i : Fin m) :
    |(v - combine ks xs) i| ≤ 2^(k+b+n+1) := by
  rw [Pi.sub_apply, sub_eq_add_neg]
  apply sum_abs_le_pow
  · exact (coord_abs hv i).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · rw [abs_neg]
    exact (combine_abs ha hb i).trans (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem dot_abs_bound (hx : sqLen x ≤ (2:ℚ)^b)
    (hw : ∀ i, |w i| ≤ (2:ℚ)^k) :
    |dot x w| ≤ 2^(m+(b+k)) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin m, (2:ℚ)^(b+k) := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [abs_mul, pow_add]
      exact mul_le_mul (coord_abs hx i) (hw i) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        pow_add (2:ℚ) m (b+k)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)
        (by positivity)

private theorem round_abs_bound {a : ℚ} (ha : |a| ≤ 2^k) :
    |(round a : ℚ)| ≤ 2^(k+1) := by
  have he : |(round a : ℚ) - a| ≤ 2^k := by
    rw [abs_sub_comm]
    exact (abs_sub_round _).trans (le_trans (by norm_num : (1:ℚ)/2 ≤ 1)
      (one_le_pow₀ (by norm_num)))
  simpa using sum_abs_le_pow he ha

def coeffStep (m n b : ℕ) := b*n + m + b + b + n + 2

private theorem round_step (hp : 1 ≤ (2:ℚ)^(b*n) * sqLen x)
    (hx : sqLen x ≤ (2:ℚ)^b) (ha : ∀ z ∈ ks, |(z:ℚ)| ≤ 2^k)
    (hb : ∀ y ∈ xs, sqLen y ≤ (2:ℚ)^b) (hv : sqLen v ≤ (2:ℚ)^b)
    (hn : xs.length ≤ n) :
    |(round (mu x (v - combine ks xs)) : ℚ)| ≤ 2^(k+coeffStep m n b) := by
  have hpos : 0 < sqLen x := pos_of_mul_pos_right (zero_lt_one.trans_le hp) (by positivity)
  have hd := dot_abs_bound hx (remainder_abs ha hb hv hn)
  rw [show k + coeffStep m n b = m + (b + (k+b+n+1)) + b*n + 1 by unfold coeffStep; omega]
  apply round_abs_bound
  rw [mu, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, pow_add, mul_assoc]
  exact hd.trans (le_mul_of_one_le_right (by positivity) hp)

/-- Identifies the actual tail call of the coefficient recursion. -/
theorem residual_snoc (p : List (Vec m)) (x v : Vec m) :
    residual (p ++ [x]) v = proj (residual p x) (residual p v) := by
  rw [residual_append, List.map_singleton, residual_cons, List.map_nil, residual_nil]

theorem coeffs_snoc (p xs : List (Vec m)) (x v : Vec m) :
    coeffs ((x :: xs).map (residual p)) (residual p v) =
      let ks := coeffs (xs.map (residual (p ++ [x]))) (residual (p ++ [x]) v)
      round (mu (residual p x) (residual p v - combine ks (xs.map (residual p)))) :: ks := by
  have he : residual (p ++ [x]) = proj (residual p x) ∘ residual p :=
    funext (residual_snoc p x)
  rw [List.map_cons, coeffs, List.map_map, he]
  rfl

theorem coeffs_abs_prefix (hi : ∀ y ∈ p ++ xs, Integral y)
    (hg : 0 < gram (p ++ xs)) (hb : ∀ y ∈ p ++ xs, sqLen y ≤ (2:ℚ)^b)
    (hv : sqLen v ≤ (2:ℚ)^b) (hn : p.length + xs.length ≤ n) :
    ∀ z ∈ coeffs (xs.map (residual p)) (residual p v),
      |(z:ℚ)| ≤ 2^(coeffStep m n b * xs.length) := by
  induction xs generalizing p with
  | nil => simp [coeffs]
  | cons x xs ih =>
    have he : (p ++ [x]) ++ xs = p ++ x :: xs := by simp
    have hl : (p ++ [x]).length + xs.length ≤ n := by simpa [Nat.add_assoc, Nat.add_comm 1] using hn
    have ht := ih (p := p ++ [x]) (by rwa [he]) (by rwa [he]) (by rwa [he]) hl
    have hg' : 0 < gram (p ++ [x]) := by
      rw [← he, gram_append] at hg
      exact pos_of_mul_pos_left hg (gram_nonneg _)
    have hi' : ∀ y ∈ p ++ [x], Integral y := by
      rw [← he] at hi
      exact fun _ h => hi _ (List.mem_append_left _ h)
    simp only [List.length_cons] at hn
    have hp := pivot_lower hi' hg' (fun _ h => hb _ (List.mem_append_left _ h))
      (show p.length ≤ n by omega)
    have hx := (residual_sq_le p x).trans (hb x (List.mem_append_right _ List.mem_cons_self))
    have hb' : ∀ y ∈ xs.map (residual p), sqLen y ≤ (2:ℚ)^b := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      exact (residual_sq_le p w).trans (hb _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw)))
    have hc := round_step hp hx ht hb' ((residual_sq_le p v).trans hv) (by simp; omega)
    rw [coeffs_snoc, List.length_cons, Nat.mul_succ]
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hc
    · exact (ht _ hz).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))

def coeffBits (m n b : ℕ) := coeffStep m n b * n + 1

theorem coeffs_bits (hi : ∀ y ∈ xs, Integral y)
    (hg : 0 < gram xs) (hb : ∀ y ∈ xs, sqLen y ≤ (2:ℚ)^b)
    (hv : sqLen v ≤ (2:ℚ)^b) :
    ∀ z ∈ coeffs xs v, z.natAbs.size ≤ coeffBits m xs.length b := by
  have he : residual ([] : List (Vec m)) = id := funext residual_nil
  have h := coeffs_abs_prefix (p := []) (xs := xs) hi hg hb hv
    (show 0 + xs.length ≤ xs.length by omega)
  rw [he, List.map_id] at h
  exact fun _ hz => int_bits_of_abs (h _ hz)

end PlanarHgas.Lattice
