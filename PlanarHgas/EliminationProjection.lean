import PlanarHgas.EliminationCramer
import PlanarHgas.DenseHermiteLinear
import Mathlib.Tactic.LinearCombination

/-!
# Projection onto uneliminated coordinates

The pivot rows and original pivot columns determine a nonsingular
subsystem. Every projected vector differs from the original vector by
a combination of these columns, with coefficients given by that system.
This invariant avoids compounding a bit bound at each elimination step.
-/

namespace PlanarHgas.DenseRat.Elimination

open Polynomial Subdivision

def entry (y : List ℚ) (i : ℕ) := y[i]?.getD 0

def Fits (b : ℕ) (y : List ℚ) := ∀ i, Sized b (entry y i)

def factor (w y : List ℚ) := entry y (deg w) / lc w

def cancel (w y : List ℚ) := sub y (scale (factor w y) w)

def basis (n : ℕ) := shift n [1]

theorem solve_succ (n : ℕ) (f : List ℚ → List ℚ) (a : List ℚ) :
    linearSolve (n+1) f a =
      let w := f (basis n)
      let u := linearSolve n (fun y => cancel w (f y)) (cancel w a)
      add u (scale (factor w a - factor w (f u)) (basis n)) := by
  rw [linearSolve]
  rfl

variable {n b m k : ℕ} {w y : List ℚ} {P : List ℚ → List ℚ}

theorem Fits.mono (h : Fits b y) (hb : b ≤ k) : Fits k y :=
  fun i => (h i).mono hb

theorem Fits.mem (h : Fits b y) : ∀ x ∈ y, Sized b x := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  simpa [entry,List.getElem?_eq_getElem hi] using h i

theorem Fits.of_mem (hb : 0 < b) (h : ∀ x ∈ y, Sized b x) : Fits b y := by
  intro i
  by_cases hi : i < y.length
  · simpa [entry,List.getElem?_eq_getElem hi] using h _ (List.getElem_mem hi)
  · simpa [entry,List.getElem?_eq_none (not_lt.mp hi)] using Sized.zero.mono hb

theorem entry_lc (w : List ℚ) : entry w (deg w) = lc w := by
  apply Rat.cast_injective (α := ℝ)
  rw [entry,lc_eq,deg_eq,← coeff_poly]
  rfl

theorem entry_cancel (w y : List ℚ) (i : ℕ) :
    entry (cancel w y) i = entry y i - factor w y * entry w i := by
  apply Rat.cast_injective (α := ℝ)
  unfold entry
  rw [Rat.cast_sub,Rat.cast_mul,← coeff_poly,← coeff_poly,← coeff_poly,
    cancel,poly_sub,poly_scale,coeff_sub,coeff_C_mul]

def Eliminates (n b : ℕ) (P : List ℚ → List ℚ) : Prop :=
  ∃ (m : ℕ) (_ : m ≤ n) (u : ℕ → Fin m → ℚ) (t : ℕ → Prop),
    (∀ i j, Sized b (u i j)) ∧
    (∀ z : Fin m → ℚ, (∀ i, t i → ∑ j, u i j * z j = 0) → z = 0) ∧
    (∀ y i, t i → entry (P y) i = 0) ∧
    ∀ y, ∃ z : Fin m → ℚ, ∀ i, entry (P y) i = entry y i - ∑ j, u i j * z j

theorem Eliminates.start (b : ℕ) : Eliminates 0 b id := by
  refine ⟨0,le_rfl,0,fun _ => False,fun i j => j.elim0,fun _ _ => Subsingleton.elim _ _,
    fun _ _ h => h.elim,fun y => ⟨0,fun i => ?_⟩⟩
  simp

theorem Eliminates.step (h : Eliminates n b P) (hw : Fits b w) :
    Eliminates (n+1) b (fun y => cancel (P w) (P y)) := by
  obtain ⟨m,hm,u,t,hu,hker,hvan,hres⟩ := h
  let r := deg (P w)
  by_cases hz : lc (P w) = 0
  · refine ⟨m,by omega,u,t,hu,hker,?_,?_⟩
    · intro y i hi
      rw [entry_cancel,factor,hz,div_zero,zero_mul,sub_zero,hvan y i hi]
    · intro y
      obtain ⟨z,hz'⟩ := hres y
      exact ⟨z,fun i => by rw [entry_cancel,factor,hz,div_zero,zero_mul,sub_zero,hz']⟩
  let v := fun i => Fin.cons (α := fun _ : Fin (m+1) => ℚ) (entry w i) (u i)
  obtain ⟨c,hc⟩ := hres w
  have hsum (i : ℕ) (a : ℚ) (x : Fin m → ℚ) :
      ∑ j, v i j * Fin.cons (α := fun _ : Fin (m+1) => ℚ) a x j =
        entry w i * a + ∑ j, u i j * x j := by
    simp [v,Fin.sum_univ_succ]
  refine ⟨m+1,Nat.succ_le_succ hm,v,fun i => t i ∨ i = r,?_,?_,?_,?_⟩
  · intro i j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [v] using hw i
    · simpa [v] using hu i k
  · intro z he
    have key (i : ℕ) (hi : t i ∨ i = r) :
        ∑ j, u i j * (z j.succ + c j * z 0) = -(entry (P w) i * z 0) := by
      specialize he i hi
      simp only [v,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at he
      simp_rw [mul_add,← mul_assoc]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,hc]
      linear_combination he
    have hx : (fun j : Fin m => z j.succ + c j * z 0) = 0 := by
      apply hker
      intro i hi
      rw [key i (.inl hi),hvan w i hi,zero_mul,neg_zero]
    have hr := key r (.inr rfl)
    have hz' : z 0 = 0 := by
      change ∑ j, u r j * (fun j : Fin m => z j.succ + c j * z 0) j = _ at hr
      rw [hx,show entry (P w) r = lc (P w) from entry_lc _] at hr
      simp [hz] at hr
      exact hr
    funext j
    exact Fin.cases hz' (fun k => by simpa [hz'] using congrFun hx k) j
  · intro y i hi
    rw [entry_cancel]
    rcases hi with hi|rfl
    · rw [hvan y i hi,hvan w i hi,mul_zero,sub_zero]
    · rw [show entry (P w) r = lc (P w) from entry_lc _,factor,div_mul_cancel₀ _ hz]
      exact sub_self _
  · intro y
    obtain ⟨x,hx⟩ := hres y
    let a := factor (P w) (P y)
    refine ⟨Fin.cons (α := fun _ : Fin (m+1) => ℚ) a (fun j => x j - c j * a),fun i => ?_⟩
    rw [hsum,entry_cancel,hx,hc]
    simp_rw [mul_sub,← mul_assoc]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul]
    unfold a
    ring

/-- Cost of projecting a vector of size k after at most n pivots on columns
of size b. The two parameters are separate to cover back substitution. -/
def projectedBits (n b k : ℕ) := k + sumBits n b (solutionBits n (b+k)) + 1

theorem projectedBits_mono {n' b' k' : ℕ} (hn : n ≤ n') (hb : b ≤ b') (hk : k ≤ k') :
    projectedBits n b k ≤ projectedBits n' b' k' := by
  unfold projectedBits sumBits solutionBits
  gcongr

theorem Eliminates.bits (h : Eliminates n b P) (hy : Fits k y) :
    Fits (projectedBits n b k) (P y) := by
  classical
  obtain ⟨m,hm,u,t,hu,hker,hvan,hres⟩ := h
  obtain ⟨z,hz⟩ := hres y
  let U := fun i j => if t i then u i j else 0
  let Y := fun i => if t i then entry y i else 0
  have h₁ (i j) : Sized (b+k) (U i j) := by
    unfold U
    split
    · exact (hu i j).mono (by omega)
    · exact Sized.zero.mono ((hy i).pos.trans_le (Nat.le_add_left _ _))
  have h₂ (i) : Sized (b+k) (Y i) := by
    unfold Y
    split
    · exact (hy i).mono (by omega)
    · exact Sized.zero.mono ((hy i).pos.trans_le (Nat.le_add_left _ _))
  have h₃ (i) : ∑ j, U i j * z j = Y i := by
    by_cases hi : t i
    · have hi' := hvan y i hi
      rw [hz,sub_eq_zero] at hi'
      simpa only [U,Y,if_pos hi] using hi'.symm
    · simp [U,Y,hi]
  have h₄ (v : Fin m → ℚ) (hv : ∀ i, ∑ j, U i j * v j = 0) : v = 0 :=
    hker v (fun i hi => by simpa only [U,if_pos hi] using hv i)
  have hb := system_sized U Y z h₁ h₂ h₃ h₄
  intro i
  rw [hz]
  exact ((hy i).sub (sum_sized (u i) z (hu i) hb)).mono
    (projectedBits_mono hm le_rfl le_rfl)

end PlanarHgas.DenseRat.Elimination
