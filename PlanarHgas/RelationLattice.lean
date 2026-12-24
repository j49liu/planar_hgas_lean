import PlanarHgas.LatticeSeek
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

/-! The integer relation lattice for a list of rounded monomial values.
The first coordinates record the coefficients. The last coordinate is
their integer linear combination of the rounded values. -/

namespace PlanarHgas.TraceTest
open Lattice

variable {d : ℕ} (w : Fin (d+1) → ℤ)

def row (i : Fin (d+1)) : Vec (d+2) :=
  Fin.snoc (α := fun _ => ℚ) (fun j => if j = i then 1 else 0) (w i : ℚ)

def rows : List (Vec (d+2)) := List.ofFn (row w)

def code (c : Fin (d+1) → ℤ) : Vec (d+2) :=
  Fin.snoc (α := fun _ => ℚ) (fun j => (c j : ℚ)) (↑(∑ i, c i * w i) : ℚ)

/-- For a vector in the relation lattice, each initial coordinate has
denominator one. Taking the numerators therefore recovers the coefficients. -/
def decode (v : Vec (d+2)) : Fin (d+1) → ℤ := fun i => (v i.castSucc).num

@[simp] theorem row_first (i j : Fin (d+1)) :
    row w i j.castSucc = if j = i then 1 else 0 := by rw [row,Fin.snoc_castSucc]

@[simp] theorem row_last (i : Fin (d+1)) :
    row w i (Fin.last (d+1)) = (w i : ℚ) := by rw [row,Fin.snoc_last]

@[simp] theorem code_first (c : Fin (d+1) → ℤ) (i : Fin (d+1)) :
    code w c i.castSucc = (c i : ℚ) := by rw [code,Fin.snoc_castSucc]

@[simp] theorem code_last (c : Fin (d+1) → ℤ) :
    code w c (Fin.last (d+1)) = (↑(∑ i, c i * w i) : ℚ) := by rw [code,Fin.snoc_last]

@[simp] theorem rows_length : (rows w).length = d+1 := List.length_ofFn

theorem rows_ne_nil : rows w ≠ [] := by
  intro h
  have := rows_length w
  simp [h] at this

theorem rows_integral : ∀ x ∈ rows w, Integral x := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  intro j
  cases j using Fin.lastCases with
  | last => exact ⟨w i,row_last w i⟩
  | cast j => exact ⟨if j = i then 1 else 0,by split <;> simp_all⟩

theorem row_independent : LinearIndependent ℚ (row w) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h j
  have he := congrFun h j.castSucc
  simpa [Finset.sum_apply] using he

theorem rows_independent : LinearIndependent ℚ (rows w).get := by
  have he : (rows w).get = row w ∘ Fin.cast (rows_length w) := by
    funext i
    exact List.get_ofFn _ _
  rw [he]
  exact (row_independent w).comp _ (Fin.cast_injective _)

theorem sqLen_row (i : Fin (d+1)) : sqLen (row w i) = 1 + (w i : ℚ)^2 := by
  rw [sqLen,dot,Fin.sum_univ_castSucc]
  simp [sq]

theorem rows_bound {b : ℕ} (h : ∀ i, |w i| ≤ (2 : ℤ)^b) :
    ∀ x ∈ rows w, sqLen x ≤ (2 : ℚ)^(2*b+1) := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  have he : |(w i : ℚ)| ≤ (2 : ℚ)^b := by exact_mod_cast h i
  have hsq := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hsq
  have h1 : (1 : ℚ) ≤ (2^b)^2 := one_le_pow₀ (one_le_pow₀ (by decide))
  rw [sqLen_row, pow_succ (2 : ℚ), Nat.mul_comm 2 b, pow_mul]
  linarith

theorem sum_rows (c : Fin (d+1) → ℤ) : (∑ i, c i • row w i) = code w c := by
  funext j
  cases j using Fin.lastCases with
  | last => simp [Finset.sum_apply, zsmul_eq_mul]
  | cast j => simp [Finset.sum_apply, zsmul_eq_mul]

theorem mem_lattice_iff (v : Vec (d+2)) :
    v ∈ lattice (rows w) ↔ ∃ c, v = code w c := by
  have he : {x | x ∈ rows w} = Set.range (row w) := by
    ext x
    exact List.mem_ofFn
  rw [lattice,he,Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr (fun c => by rw [sum_rows,eq_comm])

theorem code_mem (c : Fin (d+1) → ℤ) : code w c ∈ lattice (rows w) :=
  (mem_lattice_iff w _).mpr ⟨c,rfl⟩

@[simp] theorem decode_code (c : Fin (d+1) → ℤ) : decode (code w c) = c := by
  funext i
  rw [decode, code_first, Rat.num_intCast]

theorem code_decode (v : Vec (d+2)) (hv : v ∈ lattice (rows w)) :
    code w (decode v) = v := by
  obtain ⟨c,rfl⟩ := (mem_lattice_iff w v).mp hv
  rw [decode_code]

theorem code_injective : Function.Injective (code w) :=
  Function.LeftInverse.injective (decode_code w)

@[simp] theorem code_zero : code w 0 = 0 := by
  rw [← sum_rows]
  simp

theorem code_ne_zero_iff (c : Fin (d+1) → ℤ) : code w c ≠ 0 ↔ c ≠ 0 := by
  rw [← code_zero w]
  exact (code_injective w).ne_iff

theorem sqLen_code (c : Fin (d+1) → ℤ) :
    sqLen (code w c) = (∑ i, (c i : ℚ)^2) + (↑(∑ i, c i * w i) : ℚ)^2 := by
  rw [sqLen,dot,Fin.sum_univ_castSucc]
  simp only [code_first,code_last,sq]

end PlanarHgas.TraceTest
