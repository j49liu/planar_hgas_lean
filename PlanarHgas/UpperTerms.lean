import PlanarHgas.DenseAlgSum
import PlanarHgas.TaylorPoint

/-! Preserve one summand for each upper-half-plane pole, including those
with equal residues or zero residue. -/
namespace PlanarHgas.Subdivision
open Polynomial DenseRat

def upperTerms (make : Point → Summand) : List Point → List Summand
  | [] => []
  | c :: cs =>
    if 0 < c.2 then make c :: upperTerms make cs else upperTerms make cs

theorem upperTerms_spec (make : Point → Summand) (h1 : ∀ c, (make c).1 = 1)
    (β : ℂ → ℝ) (cs : List Point) (z : Fin cs.length → ℂ)
    (h : ∀ i, (0 < (cs.get i).2 ↔ 0 < (z i).im) ∧
      (labelOf (make (cs.get i))).represents (β (z i))) :
    (algInput 0 (upperTerms make cs)).hasValue
      (∑ i, if 0 < (z i).im then β (z i) else 0) ∧
    (upperTerms make cs).length = ∑ i, if 0 < (z i).im then (1:ℕ) else 0 := by
  induction cs with
  | nil => simp [upperTerms,value_nil]
  | cons c cs ih =>
    have h0 : (0 < c.2 ↔ 0 < (z 0).im) ∧
        (labelOf (make c)).represents (β (z 0)) := h 0
    obtain ⟨ht,hn⟩ := ih (fun i => z i.succ) (fun i => h i.succ)
    simp only [List.length_cons,Fin.sum_univ_succ,upperTerms]
    by_cases hp : 0 < c.2
    · rw [if_pos hp,if_pos (h0.1.mp hp),if_pos (h0.1.mp hp),List.length_cons,hn,add_comm 1]
      exact ⟨(value_cons _ _ _ _).mpr ⟨_,_,h0.2,ht,by simp [h1]⟩,rfl⟩
    · rw [if_neg hp,if_neg (mt h0.1.mpr hp),if_neg (mt h0.1.mpr hp),zero_add,zero_add]
      exact ⟨ht,hn⟩

theorem upperTerms_equiv (make : Point → Summand) (h1 : ∀ c, (make c).1 = 1)
    (β : ℂ → ℝ) (cs : List Point) (s : Finset ℂ) (e : Fin cs.length ≃ ↥s)
    (h : ∀ i, (0 < (cs.get i).2 ↔ 0 < (e i : ℂ).im) ∧
      (labelOf (make (cs.get i))).represents (β (e i))) :
    (algInput 0 (upperTerms make cs)).hasValue (∑ z ∈ s with 0 < z.im, β z) ∧
    (upperTerms make cs).length = (s.filter (fun z => 0 < z.im)).card := by
  have ht (α : Type) [AddCommMonoid α] (f : ℂ → α) :
      (∑ i, if 0 < (e i : ℂ).im then f (e i) else 0) = ∑ z ∈ s with 0 < z.im, f z := by
    let g (z : ℂ) := if 0 < z.im then f z else 0
    rw [Finset.sum_filter]
    exact (e.sum_comp (fun z => g z.val)).trans (Finset.sum_coe_sort s g)
  have hs := upperTerms_spec make h1 β cs (fun i => e i) h
  rw [ht ℝ β,ht ℕ (fun _ => 1)] at hs
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using hs

end PlanarHgas.Subdivision
