import PlanarHgas.LatticeStep
import Mathlib.Tactic.Tauto

/-! Integer spans and integrality under size reduction. -/
namespace PlanarHgas.Lattice
variable {m : ℕ}

theorem lattice_mem {xs : List (Vec m)} {x : Vec m} (h : x ∈ xs) : x ∈ lattice xs :=
  Submodule.subset_span h

theorem lattice_le {xs : List (Vec m)} {M : Submodule ℤ (Vec m)} :
    lattice xs ≤ M ↔ ∀ x ∈ xs, x ∈ M := by
  rw [lattice, Submodule.span_le]
  rfl

theorem lattice_mono {xs ys : List (Vec m)} (h : xs ⊆ ys) : lattice xs ≤ lattice ys :=
  lattice_le.mpr (fun _ hx => lattice_mem (h hx))

theorem lattice_replace (p t : List (Vec m)) (x y : Vec m) :
    lattice (p ++ replace p x y :: x :: t) = lattice (p ++ x :: y :: t) := by
  let z := replace p x y
  have hs : y-z ∈ lattice (p ++ [x]) := shorten_mem (p ++ [x]) y
  have h1 : p ++ [x] ⊆ p ++ z :: x :: t := by
    intro u hu
    simp only [List.mem_append,List.mem_cons] at hu ⊢
    tauto
  have h2 : p ++ [x] ⊆ p ++ x :: y :: t := by
    intro u hu
    simp only [List.mem_append,List.mem_cons] at hu ⊢
    tauto
  have hy : y ∈ lattice (p ++ x :: y :: t) := lattice_mem (by simp)
  have hz : z ∈ lattice (p ++ z :: x :: t) := lattice_mem (by simp)
  have hz' : z ∈ lattice (p ++ x :: y :: t) := by
    simpa using (lattice _).sub_mem hy (lattice_mono h2 hs)
  have hy' : y ∈ lattice (p ++ z :: x :: t) := by
    simpa using (lattice _).add_mem (lattice_mono h1 hs) hz
  change lattice (p ++ z :: x :: t) = _
  apply le_antisymm <;> rw [lattice_le] <;> intro w hw
  · by_cases h : w = z
    · exact h.symm ▸ hz'
    · apply lattice_mem
      simp only [List.mem_append,List.mem_cons] at hw ⊢
      tauto
  · by_cases h : w = y
    · exact h.symm ▸ hy'
    · apply lattice_mem
      simp only [List.mem_append,List.mem_cons] at hw ⊢
      tauto

theorem integral_span {xs : List (Vec m)} (hi : ∀ x ∈ xs, Integral x)
    {v : Vec m} (hv : v ∈ lattice xs) : Integral v := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hi _ hx
  | zero => exact fun i => ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    intro i
    obtain ⟨u,hu⟩ := hx i
    obtain ⟨v,hv⟩ := hy i
    exact ⟨u+v,by simp [hu,hv]⟩
  | smul k x _ hx =>
    intro i
    obtain ⟨u,hu⟩ := hx i
    exact ⟨k*u,by simp [hu,zsmul_eq_mul]⟩

theorem integral_of_lattice_eq {xs ys : List (Vec m)} (hi : ∀ x ∈ xs, Integral x)
    (hl : lattice ys = lattice xs) : ∀ y ∈ ys, Integral y :=
  fun y hy => integral_span hi (by rw [← hl]; exact lattice_mem hy)

end PlanarHgas.Lattice
