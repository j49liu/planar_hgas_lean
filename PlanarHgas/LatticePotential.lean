import PlanarHgas.LatticeStep

/-! The product of the squared prefix volumes decreases by a uniform
factor at every successful exchange. -/
namespace PlanarHgas.Lattice

variable {m : ℕ}

def potential (xs : List (Vec m)) := ∏ i ∈ Finset.range xs.length, gram (xs.take i)

theorem prefix_pos {xs : List (Vec m)} (hg : 0 < gram xs) (i : ℕ) :
    0 < gram (xs.take i) := by
  have he := gram_append (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at he
  rw [he] at hg
  exact pos_of_mul_pos_left hg (gram_nonneg _)

theorem potential_lower {xs : List (Vec m)} (hi : ∀ x ∈ xs, Integral x) (hg : 0 < gram xs) :
    1 ≤ potential xs :=
  Finset.one_le_prod (fun i _ =>
    gram_ge_one (fun x hx => hi x (List.mem_of_mem_take hx)) (prefix_pos hg i))

theorem potential_upper {xs : List (Vec m)} {b : ℕ}
    (hb : ∀ x ∈ xs, sqLen x ≤ (2:ℚ)^b) :
    potential xs ≤ 2^(b * xs.length * xs.length) := by
  have h : (1:ℚ) ≤ 2^b := one_le_pow₀ (by norm_num)
  calc
    _ ≤ ∏ _i ∈ Finset.range xs.length, ((2:ℚ)^b)^xs.length := by
      refine Finset.prod_le_prod (fun _ _ => gram_nonneg _) (fun i _ =>
        (gram_bound h (fun x hx => hb x (List.mem_of_mem_take hx))).trans ?_)
      exact pow_le_pow_right₀ h (by simp)
    _ = _ := by rw [Finset.prod_const,Finset.card_range,pow_mul,pow_mul]

private theorem unchanged (p t : List (Vec m)) (x y : Vec m) (i : ℕ)
    (hi : i ≠ p.length + 1) :
    gram ((p ++ replace p x y :: x :: t).take i) = gram ((p ++ x :: y :: t).take i) := by
  by_cases hh : i ≤ p.length
  · rw [List.take_append_of_le_length hh,List.take_append_of_le_length hh]
  rw [List.take_append,List.take_append,List.take_of_length_le (by omega : p.length ≤ i),
    show i - p.length = i - p.length - 2 + 1 + 1 by omega]
  simp only [List.take_succ_cons]
  exact gram_replace _ _ _ _

theorem potential_decrease {p : List (Vec m)} {x y : Vec m} (hd : dropTest p x y = true)
    (t : List (Vec m)) :
    potential (p ++ replace p x y :: x :: t) ≤ 3/4 * potential (p ++ x :: y :: t) := by
  let S := Finset.range (p.length + (t.length+1+1))
  have hm : p.length+1 ∈ S := by simp [S]
  simp only [potential,List.length_append,List.length_cons]
  rw [← Finset.prod_erase_mul _ _ hm,← Finset.prod_erase_mul S
    (fun i => gram ((p ++ x :: y :: t).take i)) hm]
  rw [Finset.prod_congr rfl (fun i hi => unchanged p t x y i (Finset.mem_erase.mp hi).1)]
  rw [mul_left_comm (3/4 : ℚ)]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun _ _ => gram_nonneg _))
  simpa [List.take_append,List.take_of_length_le (Nat.le_succ p.length)] using gram_decrease hd

end PlanarHgas.Lattice
