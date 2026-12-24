import PlanarHgas.HermitePolynomial
import PlanarHgas.FPDense
import PlanarHgas.FPList

/-! Evaluating a stored list of elimination pivots in the typed
binary model. Any list is allowed at this level. A single common
denominator for the accumulator prevents an exponential size estimate. -/

namespace PlanarHgas.DenseRat.Binary

open BitModel Elimination LongDivision Height Polynomial
open private scaled from PlanarHgas.DivisionHeight

variable {w y : Coefs} {k n : ℕ}

theorem factor_fp : FP (fun t : Coefs × Coefs => factor t.1 t.2) := by
  have he : FP (fun t : Coefs × Coefs => entry t.2 (deg t.1)) := by
    apply ((FP.id.snd.getElem? (deg_fp.comp FP.id.fst)).option (.const 0) FP.id.snd).congr
    intro t
    unfold entry
    cases t.2[deg t.1]? <;> rfl
  exact he.qdiv (lc_fp.comp FP.id.fst)

theorem cancel_fp : FP (fun t : Coefs × Coefs => Elimination.cancel t.1 t.2) :=
  sub_fp.comp (FP.id.snd.pair (scale_fp.comp (factor_fp.pair FP.id.fst)))

private theorem pivot_row (hy : Row k y) (hw : Box n w) :
    Row (k+n+inputCost n n+1) (Elimination.cancel w y) := by
  obtain ⟨d,hd,hd',hY⟩ := hy
  obtain ⟨e,he,he',hW⟩ := input hw.len hw.fit.mem
  let D := d * ((lc w)⁻¹).den
  have hD : 0 < D := Nat.mul_pos hd (Rat.den_pos _)
  have hD' : D ≤ 2^(k+n) := by
    rw [pow_add]
    exact Nat.mul_le_mul hd' (Nat.size_le.mp hw.lead.inv.2).le
  have he₁ : (entry y (deg w)).den ∣ d ∧ |entry y (deg w)| ≤ 2^k := by
    by_cases h : deg w < y.length
    · rw [entry,List.getElem?_eq_getElem h,Option.getD_some]
      exact ⟨hY.den _ (List.getElem_mem h),(le_mass (List.getElem_mem h)).trans hY.norm⟩
    simp [entry,List.getElem?_eq_none (not_lt.mp h)]
  have hr : factor w y = entry y (deg w) * (lc w)⁻¹ := div_eq_mul_inv _ _
  have he₂ : (factor w y).den ∣ D := by
    rw [hr]
    exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul he₁.1 dvd_rfl)
  have he₃ : |factor w y| ≤ 2^(k+n) := by
    rw [hr,abs_mul,pow_add]
    exact mul_le_mul he₁.2 (abs_sized hw.lead.inv) (abs_nonneg _) (by positivity)
  refine ⟨D*e,Nat.mul_pos hD he,?_,?_⟩
  · rw [pow_succ,pow_add]
    exact (Nat.mul_le_mul hD' he').trans (Nat.le_mul_of_pos_right _ (by decide))
  · exact (hY.mono ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
      (by omega : k ≤ k+n+inputCost n n)).sub (scaled hW he₃ he₂)

def project (ws : List Coefs) (y : Coefs) := ws.foldr Elimination.cancel y

private theorem pivot_bound (ws : List Coefs) (hw : bits ws ≤ n) (hy : Box (n+1) y) :
    Row (inputCost (n+1) (n+1)+ws.length*(n+1+inputCost (n+1) (n+1)+1)) (project ws y) := by
  induction ws with
  | nil => simpa [project] using input hy.len hy.fit.mem
  | cons w ws ih =>
    rw [bits_cons] at hw
    have hb := pivot_row (ih (by omega)) (coefs_box (a := w) (n := n) (by omega))
    rw [List.length_cons,Nat.succ_mul]
    exact hb.mono (by omega)

theorem project_fp : FP (fun t : List Coefs × Coefs => project t.1 t.2) := by
  let W := fun n => inputCost (n+1) (n+1) + n*(n+1+inputCost (n+1) (n+1)+1)
  have hp : Poly (fun n => W n+W n+1) := by unfold W inputCost; fun_prop
  obtain ⟨p,hp⟩ := hp
  let step := fun t : (List Coefs × Coefs) × Coefs × Coefs =>
    Elimination.cancel t.2.1 t.2.2
  have hf : FP step := cancel_fp.comp FP.id.snd
  apply FP.reduce FP.id.fst FP.id.snd hf (coefsCost p)
  rintro ⟨ws,y⟩ s hs
  apply coefs_le
  let n := bits (ws,y)
  have h₁ : bits s ≤ n := (bits_suffix hs).trans (Nat.le_add_right _ _)
  have h₂ : bits y ≤ n := Nat.le_add_left _ _
  have hr : Row (W n) (project s y) :=
    (pivot_bound s h₁ (coefs_box h₂)).mono (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ ((length_le _).trans h₁)) _)
  rw [← hp]
  refine ⟨?_,Fits.of_mem (Nat.succ_pos _) hr.bits⟩
  obtain ⟨_,_,_,hT⟩ := hr
  exact hT.len.trans (show W n ≤ W n + W n + 1 by omega)

end PlanarHgas.DenseRat.Binary
