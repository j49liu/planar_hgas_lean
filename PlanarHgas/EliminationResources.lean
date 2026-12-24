import PlanarHgas.EliminationHermite

/-!
# Resources of the elimination phase on integer Hermite inputs

The maximum degree n of the two original polynomials and their coefficient
bound 2^τ control all projection and substitution arithmetic. The field
operation count is for the elimination itself. Evaluation of the original
operator (polynomial arithmetic and division) is charged separately.
-/

namespace PlanarHgas.DenseRat.Elimination

open Polynomial Subdivision

variable {n m N b k : ℕ} {a : List ℚ} {f : List ℚ → List ℚ}

theorem eliminationBits_mono {n' b' : ℕ} (hn : n ≤ n') (hb : b ≤ b') :
    eliminationBits n b ≤ eliminationBits n' b' := by
  unfold eliminationBits workBits argumentBits projectedBits sumBits solutionBits
  gcongr

/-- In addition to the solution, bound the vectors transformed at
each stage and all scalar operations in cancellation and recovery. -/
structure Resources (N m B : ℕ) (f : List ℚ → List ℚ) (a : List ℚ) : Prop where
  arguments : ∀ y, Argument N f a y → y.length ≤ m ∧ Fits B y
  calls : ∀ {j P}, Path N f j P → ∀ y, Argument N f a y → (P y).length ≤ m ∧ Fits B (P y)
  solutions : ∀ {j P}, Path N f j P →
    (partialSolution j f P a).length = j ∧ Fits B (partialSolution j f P a)
  cancels : ∀ {j P}, Path N f (j+1) P → ∀ y, Argument N f a y →
    CancelBound B (P (f (basis j))) (P y)
  recoveries : ∀ {j P}, Path N f (j+1) P → RecoveryBound B j f P a

theorem System.resources (hs : System N b f a) (ha : a.length ≤ m)
    (hf : ∀ y : List ℚ, y.length ≤ N → (f y).length ≤ m)
    {B : ℕ} (hB : eliminationBits N b ≤ B) : Resources N m B f a := by
  have h₁ : workBits N b ≤ B := by unfold eliminationBits at hB; omega
  have h₂ : solutionBits N b ≤ B := by unfold eliminationBits at hB; omega
  have h₃ : argumentBits N b ≤ B := by unfold workBits projectedBits at h₁; omega
  have hc (j : ℕ) (hj : j < N) := hf (basis j) (by rw [basis_length]; exact hj)
  have hl (y) (hy : Argument N f a y) : y.length ≤ m := by
    cases hy with
    | target => exact ha
    | column j hj => exact hc j hj
    | recover h => exact hf _ (by unfold partialSolution; rw [solve_length]; exact h.le)
  exact ⟨fun y hy => ⟨hl y hy,(hs.argument hy).mono h₃⟩,
    fun h y hy => ⟨h.length hc (hl y hy),(hs.project h hy).mono h₁⟩,
    fun h => ⟨solve_length ..,(hs.solution h).mono h₂⟩,
    fun h _ hy => hs.cancel_bound h hy hB,fun h => hs.recovery h hB⟩

theorem integer_data {x : List ℤ} (h : (intPoly x).natDegree ≤ n)
    (hc : ∀ i, |(intPoly x).coeff i| ≤ (2 : ℤ)^b) : Data n (b+1) (asRat x) := by
  refine ⟨by rwa [deg_asRat],fun i => ?_⟩
  have he : entry (asRat x) i = ((intPoly x).coeff i : ℚ) := by
    rw [entry,asRat,List.getElem?_map,coeff_intPoly]
    cases x[i]? <;> simp
  have hm := hc i
  rw [← Int.natCast_natAbs] at hm
  have hs : ((intPoly x).coeff i).natAbs.size ≤ b+1 :=
    (Nat.size_le_size (show ((intPoly x).coeff i).natAbs ≤ 2^b by exact_mod_cast hm)).trans_eq
      Nat.size_pow
  rw [he]
  simp [Sized,hs,Nat.size_one]

def hermiteWorkBits (n τ : ℕ) := eliminationBits n (systemBits n (τ+1))

/-- The actual solver used by `primitiveNum`. Setting C = 0 counts
only eliminations and substitutions. Setting C = 1 adds one unit for
each call of the original operator. The bound holds for any charge C. -/
theorem hermite_linear_resources {A D : List ℤ} {τ : ℕ}
    (ha : (intPoly A).natDegree ≤ n) (hd : (intPoly D).natDegree ≤ n)
    (hne : intPoly D ≠ 0)
    (ca : ∀ i, |(intPoly A).coeff i| ≤ (2 : ℤ)^τ)
    (cd : ∀ i, |(intPoly D).coeff i| ≤ (2 : ℤ)^τ) :
    let a := asRat A
    let d := asRat D
    let G := gcd d (deriv d)
    let B := squarefreePart d
    let F := column G B
    let y := rhs a G
    deg G ≤ n ∧ Resources (deg G) (n+n) (hermiteWorkBits n τ) F y ∧
    ∀ C : ℕ, let run := counted (deg G) (fun z => (F z,C)) y
      run.1 = primitiveNum a G B ∧ run.2 ≤ opBound n (n+n) C := by
  intro a d G B F y
  have hn : poly d ≠ 0 := by
    unfold d
    rw [← cast_intPoly]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℝ)).mpr hne
  have hd' := integer_data hd cd
  have hg : deg G ≤ n := (factors hd' hn).1.degree
  have hne' : poly G ≠ 0 := by
    have he : poly G * poly B = poly d := by
      unfold G B
      rw [poly_gcd,poly_deriv,gcd_mul_squarefreePart]
    exact left_ne_zero_of_mul (he.trans_ne hn)
  have hr (u : List ℚ) : (rem u (mul G G)).length ≤ n+n := by
    apply (rem_length u ((lc_ne_zero_iff _).mpr
      (by rw [poly_mul]; exact mul_ne_zero hne' hne'))).trans
    rw [deg_eq,poly_mul]
    apply natDegree_mul_le.trans
    rw [← deg_eq]
    exact Nat.add_le_add hg hg
  have hs := primitive_system (integer_data ha ca) hd' hn
  refine ⟨hg,hs.resources (hr _) (fun _ _ => hr _) (eliminationBits_mono hg le_rfl),?_⟩
  intro C run
  constructor
  · unfold run
    rw [counted_eq,primitive_eq]
  · have hu := counted_bound (n := deg G) (m := n+n) (C := C)
      (f := fun z => (F z,C)) y (fun z _ => ⟨hr _,le_rfl⟩)
    exact hu.trans (by unfold opBound; gcongr)

end PlanarHgas.DenseRat.Elimination
