import PlanarHgas.TaylorPoint
import Mathlib.Tactic.Linarith

/-! One Gaussian rational representative per root. Deduplication compares
squared rational distances, without access to the roots themselves. -/
namespace PlanarHgas.Subdivision

def close (e : ℚ) (c d : Point) : Bool := decide (norm2 (c-d) < (2*e)^2)

def cluster (e : ℚ) : List Point → List Point
  | [] => []
  | c :: cs =>
    let ds := cluster e cs
    if ds.any (close e c) then ds else c :: ds

theorem close_iff {e : ℚ} (he : 0 < e) (c d : Point) :
    close e c d = true ↔ dist (embed c) (embed d) < 2 * (e : ℝ) := by
  have hh : embed (c-d) = embed c - embed d := by apply Complex.ext <;> simp
  rw [close,decide_eq_true_eq,← Rat.cast_lt (K := ℝ),norm2_eq,hh,dist_eq_norm]
  push_cast
  exact sq_lt_sq₀ (norm_nonneg _) (by positivity)

theorem cluster_subset (e : ℚ) (cs : List Point) : cluster e cs ⊆ cs := by
  induction cs with
  | nil => simp [cluster]
  | cons c cs ih =>
    rw [cluster]
    split
    · exact List.Subset.trans ih (List.subset_cons_of_subset _ (List.Subset.refl _))
    · exact List.cons_subset_cons _ ih

theorem cluster_cover {e : ℚ} (he : 0 < e) (cs : List Point) (c : Point) (hc : c ∈ cs) :
    ∃ d ∈ cluster e cs, dist (embed c) (embed d) < 2 * (e : ℝ) := by
  induction cs with
  | nil => simp at hc
  | cons x xs ih =>
    rw [cluster]
    rcases List.mem_cons.mp hc with rfl|hc
    · split
      · rename_i h
        simpa only [List.any_eq_true,close_iff he] using h
      · exact ⟨_,List.mem_cons_self,by rw [dist_self]; positivity⟩
    · obtain ⟨d,hd,hd'⟩ := ih hc
      exact ⟨d, by split; exact hd; exact List.mem_cons_of_mem _ hd,hd'⟩

theorem cluster_spaced {e : ℚ} (he : 0 < e) (cs : List Point) :
    (cluster e cs).Pairwise (fun c d => 2 * (e:ℝ) ≤ dist (embed c) (embed d)) := by
  induction cs with
  | nil => simp [cluster]
  | cons c cs ih =>
    rw [cluster]
    split
    · exact ih
    · rename_i h
      rw [List.pairwise_cons]
      exact ⟨fun d hd => le_of_not_gt (fun ht =>
        h (List.any_eq_true.mpr ⟨_,hd,(close_iff he _ _).mpr ht⟩)),ih⟩

theorem cluster_equiv {e : ℚ} (he : 0 < e) {cs : List Point} {S : Finset ℂ}
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 4 * (e:ℝ) ≤ ‖z-w‖)
    (hnear : ∀ c ∈ cs, ∃ z ∈ S, ‖z-embed c‖ < (e:ℝ))
    (hcover : ∀ z ∈ S, ∃ c ∈ cs, ‖z-embed c‖ < (e:ℝ)) :
    ∃ E : Fin (cluster e cs).length ≃ ↥S,
      ∀ i, ‖embed ((cluster e cs).get i) - (E i : ℂ)‖ < (e:ℝ) := by
  let xs := cluster e cs
  have hx (i : Fin xs.length) : ∃ z : ↥S, dist (z:ℂ) (embed (xs.get i)) < (e:ℝ) := by
    obtain ⟨z,hz,hd⟩ := hnear _ (cluster_subset e cs (xs.get_mem i))
    exact ⟨⟨z,hz⟩,by rwa [dist_eq_norm]⟩
  choose f hf using hx
  have hne (i j : Fin xs.length) (h : i < j) : f i ≠ f j := by
    intro hsame
    have hd := (List.pairwise_iff_get.mp (cluster_spaced he cs)) i j h
    change 2 * (e : ℝ) ≤ dist (embed (xs.get i)) (embed (xs.get j)) at hd
    have hi := hf i
    rw [hsame] at hi
    linarith [hf j,dist_triangle_left (embed (xs.get i)) (embed (xs.get j)) (f j : ℂ)]
  have hinj : Function.Injective f := by
    intro i j hij
    exact le_antisymm (le_of_not_gt (fun h => hne _ _ h hij.symm))
      (le_of_not_gt (fun h => hne _ _ h hij))
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨c,hc,hz⟩ := hcover _ z.property
    obtain ⟨d,hd,ht⟩ := cluster_cover he cs c hc
    obtain ⟨i,rfl⟩ := List.get_of_mem hd
    refine ⟨i,Subtype.ext ?_⟩
    by_contra h
    have hlow := hsep _ (f i).property _ z.property h
    rw [← dist_eq_norm,dist_comm] at hlow
    rw [← dist_eq_norm] at hz
    have hi := hf i
    rw [dist_comm] at hi
    exact hlow.not_gt ((dist_triangle4 _ (embed c) (embed (xs.get i)) _).trans_lt
      (by linarith))
  refine ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,fun i => ?_⟩
  rw [← dist_eq_norm,dist_comm]
  exact hf i

end PlanarHgas.Subdivision
