import PlanarHgas.BooleanDegree
import Mathlib.Data.Fintype.Pigeonhole

/-! A degree-d polynomial over the two-element field must disagree
with majority on at least binomial(n,k) inputs when 2(k+d) < n. -/
namespace PlanarHgas.Circuits.Lower
open Finset
noncomputable section
variable {n k d : ℕ}

abbrev Layer (n k : ℕ) := ↥((univ : Cube n).powersetCard k)

theorem layer_card (s : Layer n k) : s.val.card = k :=
  (mem_powersetCard.mp s.property).2

def interpolate (c : Layer n k → Bit) : Fn n :=
  ∑ s, fun x => c s * mono s.val x

theorem interpolate_low (c : Layer n k → Bit) : Low k (interpolate c) :=
  Low.sum _ (fun i => (Low.mon i.val (layer_card i).le).scale (c i))

theorem interpolate_val (c : Layer n k → Bit) (s : Layer n k) :
    interpolate c s.val = c s := by
  unfold interpolate
  change Pi.evalRingHom (fun _ : Cube n => Bit) s.val (∑ t, fun x => c t * mono t.val x) = c s
  rw [map_sum,sum_eq_single_of_mem s (mem_univ s)]
  · simp [mono]
  intro t _ ht
  have h : ¬t.val ⊆ s.val := fun h => ht (Subtype.ext (eq_of_subset_of_card_le h
    (by rw [layer_card,layer_card])))
  simp [mono,h]

theorem add_zero_iff (u v : Bit) : u + v = 0 ↔ u = v := by
  revert u v
  decide

theorem annihilator (s : Finset (Cube n)) (hs : s.card < n.choose k) :
    ∃ q : Fn n, Low k q ∧ (∀ x ∈ s, q x = 0) ∧ ∃ y, q y ≠ 0 := by
  let f := fun c : Layer n k → Bit => fun x : s => interpolate c x.val
  have hc : Fintype.card (↥s → Bit) < Fintype.card (Layer n k → Bit) := by
    simp only [Layer,Fintype.card_fun,Fintype.card_coe,Bit,ZMod.card,card_powersetCard,
      card_univ,Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) hs
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  refine ⟨interpolate a + interpolate b,(interpolate_low a).add (interpolate_low b),?_,?_⟩
  · intro x hx
    exact (add_zero_iff ..).mpr (congrFun he ⟨x,hx⟩)
  by_contra! hz
  apply hne
  funext i
  simpa only [Pi.add_apply,interpolate_val,add_zero_iff] using hz i.val

def maj (x : Cube n) : Bit := if n ≤ 2*x.card then 1 else 0

theorem distance {p : Fn n} (hp : Low d p) (hd : 2*(k+d) < n)
    (s : Finset (Cube n)) (hs : ∀ x, x ∉ s → p x = maj x) :
    n.choose k ≤ s.card := by
  by_contra! hh
  obtain ⟨q,hq,hz,y,hy⟩ := annihilator s hh
  have he (x : Cube n) : (q*p) x = q x * maj x := by
    by_cases hx : x ∈ s
    · simp [hz _ hx]
    · simp only [Pi.mul_apply,hs _ hx]
  have ht (x : Cube n) (hx : x.card ≤ k+d) : (q*p) x = 0 := by
    rw [he,maj,if_neg (by omega),mul_zero]
  have high (x : Cube n) (hx : x.card ≤ k) : q xᶜ = 0 := by
    have hn : n ≤ 2*xᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
    have h := (hq.mul hp).vanish ht xᶜ
    rwa [he,maj,if_pos hn,mul_one] at h
  exact hy (by simpa using hq.reflect.vanish high yᶜ)

end
end PlanarHgas.Circuits.Lower
