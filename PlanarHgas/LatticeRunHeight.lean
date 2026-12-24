import PlanarHgas.LatticeLoopBound
import PlanarHgas.LatticeShortenHeight

/-!
# Uniform bit budgets at every iteration of lattice reduction

The prefix `p` tracks the projections already taken within a step. The
unprojected part of the initial segment being used for shortening is
`t`, and `v` is the vector being shortened. The bounds depend only on
the original dimensions and the original squared-length budget.
-/

namespace PlanarHgas.Lattice

open Subdivision

variable {m b k : ℕ} {xs p t zs : List (Vec m)} {v x : Vec m}

private theorem run_prefix_data (hi : ∀ y ∈ xs, Integral y)
    (hg : 0 < gram xs) (hb : ∀ y ∈ xs, sqLen y ≤ (2:ℚ)^b) (hk : k ≤ budget xs.length b)
    (he : run k xs = (p ++ t) ++ v :: zs) :
    (∀ y ∈ p ++ t, Integral y) ∧ 0 < gram (p ++ t) ∧
      (∀ y ∈ p ++ t, sqLen y ≤ (2:ℚ)^loopBits xs.length b) ∧
      Integral v ∧ sqLen v ≤ (2:ℚ)^loopBits xs.length b ∧ p.length + t.length ≤ xs.length := by
  have ha := run_integral hi k
  have hu := run_budget_bound hb hk
  have hp : 0 < gram (run k xs) := (run_preserves k xs).2.2.symm ▸ hg
  have hn := run_length k xs
  rw [he] at ha hu hp hn
  rw [gram_append] at hp
  simp only [List.length_append, List.length_cons] at hn
  exact ⟨fun _ h => ha _ (List.mem_append_left _ h), pos_of_mul_pos_left hp (gram_nonneg _),
    fun _ h => hu _ (List.mem_append_left _ h),
    ha _ (List.mem_append_right _ List.mem_cons_self),
    hu _ (List.mem_append_right _ List.mem_cons_self), by omega⟩

/-- Intermediate projected inputs, integer coefficients, and shortened
outputs at every depth of the recursion. -/
theorem run_prefix_sizes (hi : ∀ y ∈ xs, Integral y)
    (hg : 0 < gram xs) (hb : ∀ y ∈ xs, sqLen y ≤ (2:ℚ)^b) (hk : k ≤ budget xs.length b)
    (he : run k xs = (p ++ t) ++ v :: zs) :
    let B := loopBits xs.length b
    let R := residualBits xs.length B
    VecSized R (residual p v) ∧
      (∀ y ∈ t.map (residual p), VecSized R y) ∧
      (∀ z ∈ coeffs (t.map (residual p)) (residual p v),
        z.natAbs.size ≤ coeffBits m xs.length B) ∧
      VecSized (shortenBits m xs.length B) (shorten (t.map (residual p)) (residual p v)) := by
  obtain ⟨ha,hp,hu,hv,hw,hn⟩ := run_prefix_data hi hg hb hk he
  obtain ⟨h1,h2⟩ := prefix_vectors ha hp hu hv hw hn
  exact ⟨h1, h2, prefix_coefficients ha hp hu hw hn, prefix_shorten_bits ha hp hu hv hw hn⟩

/-- The actual tail combination, rational before rounding, and rounded integer. -/
theorem run_round_bits (hi : ∀ y ∈ xs, Integral y)
    (hg : 0 < gram xs) (hb : ∀ y ∈ xs, sqLen y ≤ (2:ℚ)^b) (hk : k ≤ budget xs.length b)
    (he : run k xs = (p ++ x :: t) ++ v :: zs) :
    let B := loopBits xs.length b
    let R := residualBits xs.length B
    let S := shortenBits m xs.length B
    let ks := coeffs (t.map (residual (p ++ [x]))) (residual (p ++ [x]) v)
    let w := residual p v - combine ks (t.map (residual p))
    VecSized S w ∧ Sized (muBits m R S) (mu (residual p x) w) ∧
      (round (mu (residual p x) w)).natAbs.size ≤ coeffBits m xs.length B := by
  obtain ⟨ha,hp,hu,hv,hw,hn⟩ := run_prefix_data hi hg hb hk he
  exact coeffs_step_bits ha hp hu hv hw (by simpa [Nat.add_assoc] using hn)

/-- Both sides of the comparison made by the adjacent-pair search. -/
theorem run_drop_bits (hi : ∀ y ∈ xs, Integral y)
    (hg : 0 < gram xs) (hb : ∀ y ∈ xs, sqLen y ≤ (2:ℚ)^b) (hk : k ≤ budget xs.length b)
    (he : run k xs = p ++ x :: v :: zs) :
    let R := residualBits xs.length (loopBits xs.length b)
    Sized (2 + dotBits m R R) (2 * sqLen (proj (residual p x) (residual p v))) ∧
      Sized (dotBits m R R) (sqLen (residual p x)) := by
  have hx := (run_prefix_sizes (p := p) (t := []) (v := x) (zs := v::zs) hi hg hb hk
    (by simpa using he)).1
  have hv := (run_prefix_sizes (p := p ++ [x]) (t := []) (v := v) (zs := zs) hi hg hb hk
    (by simpa using he)).1
  rw [residual_snoc] at hv
  exact ⟨Sized.two.mul hv.sqLen_bits, hx.sqLen_bits⟩

end PlanarHgas.Lattice
