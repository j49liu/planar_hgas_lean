import PlanarHgas.FPGenInteger
import PlanarHgas.FPGenNewton

/-! Build the ordered finite index sets for an arbitrary denominator
degree. Integer slots use the original convention of zero padding. -/
namespace PlanarHgas.BitModel.Builder
open Slp Polynomial

def indices (n : ℕ) := (Emit.Order.fin n).indices.map Fin.val

private theorem indices_eq (n : ℕ) : indices n = List.range n := by
  unfold indices Emit.Order.fin
  apply List.ext_getElem
  · simp
  intro i h k
  simp

private theorem product_fp {A B : Type} [Width A] [Width B] :
    FP (fun t : List A × List B => t.1 ×ˢ t.2) := by
  let f := fun t : (List A × List B) × A => t.1.2.map (fun b => (t.2,b))
  have hf : FP f := FP.id.fst.snd.mapWith (FP.id.fst.snd.pair FP.id.snd)
  apply (hf.flatMap.comp FP.id.fst.attachInput).congr
  intro x
  rw [List.flatMap_map]
  rfl

private theorem map_pair {A B : Type} (xs : List A) (f : A → B) :
    (xs ×ˢ xs).map (fun p => (f p.1,f p.2)) = xs.map f ×ˢ xs.map f := by
  have h (u v : List A) :
      (u ×ˢ v).map (fun p => (f p.1,f p.2)) = u.map f ×ˢ v.map f := by
    induction u with
    | nil => simp
    | cons a u ih => simp [List.product_cons,ih,Function.comp_def]
  exact h _ _

private theorem keys_eq (n : ℕ) :
    (Emit.order n).indices.map key = indices 2 ×ˢ indices n := by
  have h (xs : List (Fin 2)) (ys : List (Fin n)) :
      (xs ×ˢ ys).map key = xs.map Fin.val ×ˢ ys.map Fin.val := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [List.product_cons,ih,Function.comp_def,key]
  exact h _ _

theorem indices_fp : FP (fun v : Clock => indices v.length) := by
  apply (FP.id.length.range X (fun x => by rw [eval_X]; exact length_le _)).congr
  intro v
  exact (indices_eq _).symm

theorem shape_fp : FP (fun v : Clock => shape v.length) := by
  have hk : FP (fun v : Clock => (Emit.order v.length).indices.map key) :=
    (product_fp.comp ((FP.const (indices 2)).pair indices_fp)).congr (fun _ => (keys_eq _).symm)
  exact (hk.pair (product_fp.comp (hk.pair hk))).congr (fun v =>
    Prod.ext rfl (map_pair (Emit.order v.length).indices key).symm)

variable {A : Type} [Width A] [Frame A] {k : A → Clock} {z : A → ℤ}

theorem int_build (hk : Safe k) (hz : Safe z) : Build (fun a => integer (k a) (z a)) := by
  have h := integer_build.comp (hk.pair hz)
  dsimp only at h
  exact h

def read (xs : List ℤ) (i : ℕ) := xs[i]?.getD 0

theorem Safe.read {xs : A → List ℤ} {i : A → ℕ} (hx : Safe xs) (hi : Safe i) :
    Safe (fun a => Builder.read (xs a) (i a)) := by
  refine ⟨(hx.fp.getElem? hi.fp).getD (.const 0),?_⟩
  intro l w a h
  unfold Builder.read
  by_cases ht : i a < (xs a).length
  · rw [List.getElem?_eq_getElem ht,Option.getD_some]
    exact (hx.val h).2 _ (List.getElem_mem ht)
  rw [List.getElem?_eq_none (not_lt.mp ht),Option.getD_none]
  exact Nat.zero_le _

theorem Safe.neg (hz : Safe z) : Safe (fun a => -z a) := by
  refine ⟨hz.fp.ineg,?_⟩
  intro l w a h
  change (-z a).natAbs.size ≤ w
  rw [Int.natAbs_neg]
  exact hz.val h

theorem Safe.take {i : A → ℕ} (hk : Safe k) (hi : Safe i) :
    Safe (fun x => (k x).take (i x)) := by
  refine ⟨hk.fp.take hi.fp,?_⟩
  intro l w a h
  exact ⟨by rw [List.length_take]; exact (min_le_right _ _).trans (hk.val h).1,
    fun _ ht => (hk.val h).2 _ (List.mem_of_mem_take ht)⟩

theorem Build.ifp {p : A → Prop} [DecidablePred p] {x y : A → Gen ℕ}
    (hp : FP (fun a => decide (p a))) (hx : Build x) (hy : Build y) :
    Build (fun a => if p a then x a else y a) := by
  simpa only [decide_eq_true_eq] using Build.cond hp hx hy

end PlanarHgas.BitModel.Builder
