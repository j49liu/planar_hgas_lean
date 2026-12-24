import PlanarHgas.LatticeCoeffHeight

/-!
# Intermediate rational sizes in projection and shortening

A split `p ++ x :: xs` describes the actual recursive call at the pivot
`residual p x`. The estimates apply to each such split of an integral
basis, including the linear combination formed before rounding. Bounds
for partial sums cover the intermediate additions in the dot products.
-/

namespace PlanarHgas.Lattice

open Subdivision

variable {m b n k l : ℕ} {p xs : List (Vec m)} {x v w : Vec m} {ks : List ℤ}

def VecSized (k : ℕ) (v : Vec m) : Prop := ∀ i, Sized k (v i)

theorem VecSized.mono (hv : VecSized k v) (h : k ≤ l) : VecSized l v :=
  fun i => (hv i).mono h

theorem VecSized.sub (hv : VecSized k v) (hw : VecSized l w) : VecSized (k+l+1) (v-w) :=
  fun i => (hv i).sub (hw i)

theorem VecSized.smul {q : ℚ} (hv : VecSized k v) (hq : Sized l q) :
    VecSized (l+k) (q • v) := fun i => hq.mul (hv i)

def dotBits (m k l : ℕ) := 1 + (k+l+1)*m

theorem VecSized.partial_sum (hv : VecSized k v) (hw : VecSized l w) (s : Finset (Fin m)) :
    Sized (dotBits s.card k l) (∑ i ∈ s, v i * w i) := by
  induction s using Finset.induction_on with
  | empty => simpa [dotBits] using Sized.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (((hv i).mul (hw i)).add ih).mono (by unfold dotBits; rw [Nat.mul_succ]; omega)

theorem VecSized.dot_bits (hv : VecSized k v) (hw : VecSized l w) :
    Sized (dotBits m k l) (dot v w) := by
  simpa [dot] using hv.partial_sum hw Finset.univ

theorem VecSized.sqLen_bits (hv : VecSized k v) : Sized (dotBits m k k) (sqLen v) :=
  hv.dot_bits hv

def muBits (m k l : ℕ) := dotBits m k l + dotBits m k k

theorem VecSized.mu_bits (hv : VecSized k v) (hw : VecSized l w) :
    Sized (muBits m k l) (mu v w) := (hv.dot_bits hw).div hv.sqLen_bits

theorem VecSized.proj_bits (hv : VecSized k v) (hw : VecSized l w) :
    VecSized (l + (muBits m k l + k) + 1) (proj v w) :=
  hw.sub (hv.smul (hv.mu_bits hw))

theorem int_cast_sized {z : ℤ} (hz : z.natAbs.size ≤ k) : Sized (k+1) (z:ℚ) := by
  simp [Sized, Nat.size_one]
  omega

def combineBits (n k l : ℕ) := 1 + (k+1+l+1)*n

theorem combine_bits (ha : ∀ z ∈ ks, z.natAbs.size ≤ k)
    (hb : ∀ y ∈ xs, VecSized l y) : VecSized (combineBits xs.length k l) (combine ks xs) := by
  induction xs generalizing ks with
  | nil =>
    cases ks <;> intro i <;> simpa [combine, combineBits] using Sized.zero
  | cons y ys ih =>
    cases ks with
    | nil => exact fun _ => Sized.zero.mono (by unfold combineBits; omega)
    | cons z zs =>
      have ht := ih (ks := zs) (fun _ h => ha _ (List.mem_cons_of_mem z h))
        (fun _ h => hb _ (List.mem_cons_of_mem y h))
      have hz := (hb y List.mem_cons_self).smul (int_cast_sized (ha z List.mem_cons_self))
      rw [combine, ← Int.cast_smul_eq_zsmul ℚ, List.length_cons]
      exact fun i => ((hz i).add (ht i)).mono (by unfold combineBits; rw [Nat.mul_succ]; omega)

theorem residual_vecSized (hi : ∀ y ∈ p, Integral y) (hg : 0 < gram p)
    (hb : ∀ y ∈ p, sqLen y ≤ (2:ℚ)^b) (hv : Integral v)
    (hu : sqLen v ≤ (2:ℚ)^b) (hn : p.length ≤ n) :
    VecSized (residualBits n b) (residual p v) :=
  fun i => (residual_bits hi hg hb hv hu i).mono (by unfold residualBits; gcongr)

theorem prefix_vectors (hi : ∀ y ∈ p ++ xs, Integral y)
    (hg : 0 < gram (p ++ xs)) (hb : ∀ y ∈ p ++ xs, sqLen y ≤ (2:ℚ)^b)
    (hv : Integral v) (hu : sqLen v ≤ (2:ℚ)^b) (hn : p.length + xs.length ≤ n) :
    VecSized (residualBits n b) (residual p v) ∧
      ∀ y ∈ xs.map (residual p), VecSized (residualBits n b) y := by
  rw [gram_append] at hg
  have h {y : Vec m} := residual_vecSized (v := y) (fun _ h => hi _ (List.mem_append_left _ h))
    (pos_of_mul_pos_left hg (gram_nonneg _)) (fun _ h => hb _ (List.mem_append_left _ h))
    (n := n)
  refine ⟨h hv hu (by omega), ?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact h (hi _ (List.mem_append_right _ hz)) (hb _ (List.mem_append_right _ hz)) (by omega)

theorem prefix_coefficients (hi : ∀ y ∈ p ++ xs, Integral y)
    (hg : 0 < gram (p ++ xs)) (hb : ∀ y ∈ p ++ xs, sqLen y ≤ (2:ℚ)^b)
    (hu : sqLen v ≤ (2:ℚ)^b) (hn : p.length + xs.length ≤ n) :
    ∀ z ∈ coeffs (xs.map (residual p)) (residual p v), z.natAbs.size ≤ coeffBits m n b := by
  intro z hz
  exact (int_bits_of_abs (coeffs_abs_prefix hi hg hb hu hn _ hz)).trans
    (by unfold coeffBits; gcongr; omega)

def shortenBits (m n b : ℕ) :=
  residualBits n b + combineBits n (coeffBits m n b) (residualBits n b) + 1

theorem prefix_shorten_bits (hi : ∀ y ∈ p ++ xs, Integral y)
    (hg : 0 < gram (p ++ xs)) (hb : ∀ y ∈ p ++ xs, sqLen y ≤ (2:ℚ)^b)
    (hv : Integral v) (hu : sqLen v ≤ (2:ℚ)^b) (hn : p.length + xs.length ≤ n) :
    VecSized (shortenBits m n b) (shorten (xs.map (residual p)) (residual p v)) := by
  obtain ⟨h, ht⟩ := prefix_vectors hi hg hb hv hu hn
  have hcomb := combine_bits (prefix_coefficients hi hg hb hu hn) ht
  exact (h.sub hcomb).mono (by unfold shortenBits combineBits; rw [List.length_map]; gcongr; omega)

theorem shorten_bits (hi : ∀ y ∈ xs, Integral y)
    (hg : 0 < gram xs) (hb : ∀ y ∈ xs, sqLen y ≤ (2:ℚ)^b)
    (hv : Integral v) (hu : sqLen v ≤ (2:ℚ)^b) :
    VecSized (shortenBits m xs.length b) (shorten xs v) := by
  have he : residual ([] : List (Vec m)) = id := funext residual_nil
  simpa only [he, List.map_id, id_eq] using
    prefix_shorten_bits (p := []) (xs := xs) hi hg hb hv hu (show 0 + xs.length ≤ xs.length by omega)

/-- Every rounding step is covered, including the combination with tail
coefficients formed in the coordinates of the preceding prefix. -/
theorem coeffs_step_bits (hi : ∀ y ∈ p ++ x :: xs, Integral y)
    (hg : 0 < gram (p ++ x :: xs)) (hb : ∀ y ∈ p ++ x :: xs, sqLen y ≤ (2:ℚ)^b)
    (hv : Integral v) (hu : sqLen v ≤ (2:ℚ)^b) (hn : p.length + xs.length + 1 ≤ n) :
    let ks := coeffs (xs.map (residual (p ++ [x]))) (residual (p ++ [x]) v)
    let w := residual p v - combine ks (xs.map (residual p))
    VecSized (shortenBits m n b) w ∧
      Sized (muBits m (residualBits n b) (shortenBits m n b)) (mu (residual p x) w) ∧
      (round (mu (residual p x) w)).natAbs.size ≤ coeffBits m n b := by
  have he : (p ++ [x]) ++ xs = p ++ x :: xs := by simp
  have ht := prefix_coefficients (p := p ++ [x]) (xs := xs) (n := n)
    (by rwa [he]) (by rwa [he]) (by rwa [he]) hu (by simp; omega)
  have hl : p.length + (x::xs).length ≤ n := by simp; omega
  obtain ⟨hv', hy⟩ := prefix_vectors hi hg hb hv hu hl
  rw [List.map_cons] at hy
  have hx := hy _ List.mem_cons_self
  have hcomb := combine_bits ht (xs := xs.map (residual p))
    (fun y h => hy y (List.mem_cons_of_mem _ h))
  have hw := (hv'.sub hcomb).mono
    (show _ ≤ shortenBits m n b by unfold shortenBits combineBits; rw [List.length_map]; gcongr; omega)
  refine ⟨hw, hx.mu_bits hw, prefix_coefficients hi hg hb hu hl _ ?_⟩
  rw [coeffs_snoc]
  exact List.mem_cons_self

end PlanarHgas.Lattice
