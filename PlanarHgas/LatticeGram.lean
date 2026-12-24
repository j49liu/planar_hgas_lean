import PlanarHgas.LatticeBasic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gram determinants of rational lattices

Subtracting an appropriate multiple of row zero from every later row
leaves the projected Gram matrix as the lower right block. Expansion in
column zero gives the projection recursion, including the singular case.
On integer vectors the original matrix has integer entries, so a positive
Gram determinant is at least one.
-/

namespace PlanarHgas.Lattice

variable {m n : ℕ}

/-- The usual Gram matrix, with the vectors indexed in list order. -/
def gramMatrix (f : Fin n → Vec m) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => dot (f i) (f j)

private theorem row_orth (x y : Vec m) : dot (proj x y) x = 0 := by
  rw [dot_comm, dot_proj]

private theorem both_proj (x y z : Vec m) :
    dot (proj x y) (proj x z) = dot (proj x y) z := by
  rw [show proj x z = z - mu x z • x from rfl, dot_sub, dot_smul, row_orth, mul_zero, sub_zero]

/-- One determinant step of Gram–Schmidt elimination. -/
theorem gramMatrix_det_succ (f : Fin (n+1) → Vec m) :
    (gramMatrix f).det = sqLen (f 0) *
      (gramMatrix (fun i : Fin n => proj (f 0) (f i.succ))).det := by
  let a : Fin (n+1) → ℚ :=
    Fin.cons 0 (fun i : Fin n => -mu (f 0) (f i.succ))
  let A := Matrix.of fun i j => gramMatrix f i j + a i * gramMatrix f 0 j
  have hd : A.det = (gramMatrix f).det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const a 0 (by simp [a]) (fun _ _ => rfl)
  have hs (i : Fin n) (j : Fin (n+1)) : A i.succ j = dot (proj (f 0) (f i.succ)) (f j) := by
    rw [proj, sub_dot, smul_dot]
    simp [A, a, gramMatrix, sub_eq_add_neg]
  have hsub : A.submatrix Fin.succ Fin.succ =
      gramMatrix (fun i : Fin n => proj (f 0) (f i.succ)) := by
    ext i j
    exact (hs i j.succ).trans (both_proj _ _ _).symm
  have hz : A 0 0 = sqLen (f 0) := by simp [A, a, gramMatrix, sqLen]
  rw [← hd, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero, hsub, hz]
  simp [hs, row_orth]

theorem gram_ofFn (f : Fin n → Vec m) : gram (List.ofFn f) = (gramMatrix f).det := by
  induction n with
  | zero => simp [gram, Matrix.det_isEmpty]
  | succ n ih =>
    rw [List.ofFn_succ, gram, List.map_ofFn, ih, gramMatrix_det_succ]
    rfl

theorem gram_eq_det (xs : List (Vec m)) : gram xs = (gramMatrix xs.get).det := by
  simpa only [List.ofFn_get] using gram_ofFn xs.get

/-- Integrality is inherited from the original vectors even when projection
introduces denominators. -/
theorem gram_integral {xs : List (Vec m)} (hi : ∀ x ∈ xs, Integral x) :
    ∃ z : ℤ, gram xs = (z : ℚ) := by
  have he : ∀ i : Fin xs.length, ∀ k : Fin m, ∃ z : ℤ, xs.get i k = (z : ℚ) :=
    fun i => hi _ (xs.get_mem i)
  choose b hb using he
  let G := Matrix.of fun i j => ∑ k, b i k * b j k
  refine ⟨G.det, ?_⟩
  rw [gram_eq_det]
  change (gramMatrix xs.get).det = (Int.castRingHom ℚ) G.det
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (∑ k, xs.get i k * xs.get j k) = ((∑ k, b i k * b j k : ℤ) : ℚ)
  simp only [hb, Int.cast_sum, Int.cast_mul]

theorem gram_ge_one {xs : List (Vec m)} (hi : ∀ x ∈ xs, Integral x)
    (hp : 0 < gram xs) : 1 ≤ gram xs := by
  obtain ⟨z,hz⟩ := gram_integral hi
  rw [hz] at hp ⊢
  have hz' : 0 < z := by exact_mod_cast hp
  exact_mod_cast (show 1 ≤ z by omega)

/-- Each projection can only decrease squared lengths. -/
theorem gram_bound {xs : List (Vec m)} {B : ℚ} (hb : 1 ≤ B)
    (h : ∀ x ∈ xs, sqLen x ≤ B) : gram xs ≤ B^xs.length := by
  induction xs using gram.induct with
  | case1 => simp [gram]
  | case2 x xs ih =>
    have ht : ∀ y ∈ xs.map (proj x), sqLen y ≤ B := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact (proj_le _ _).trans (h _ (List.mem_cons_of_mem _ hz))
    rw [gram, List.length_cons, pow_succ']
    exact mul_le_mul (h _ List.mem_cons_self) (by simpa using ih (by simpa using ht))
      (gram_nonneg _) (zero_le_one.trans hb)

end PlanarHgas.Lattice
