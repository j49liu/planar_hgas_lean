import PlanarHgas.QESturm
import PlanarHgas.SignDetermination
import PlanarHgas.SignSamples
import Mathlib.Data.Set.Finite.List

/-! A finite set of parameter tests determines the entire collection of
sign patterns realized on a vertical line. -/
namespace PlanarHgas.QE
open Polynomial Sturm
noncomputable section
variable {A B C ι : Type} {R : Subring (A → ℝ)}

theorem Disc.factor [Inhabited C] {f : A → B} (hf : Disc R f) {g : A → C}
    (h : ∀ a b, f a = f b → g a = g b) : Disc R g := by
  classical
  let k := fun b => if hb : ∃ a, f a = b then g hb.choose else default
  apply (hf.map k).congr
  intro a
  have ha : ∃ b, f b = f a := ⟨a,rfl⟩
  dsimp only [k]
  rw [dif_pos ha]
  exact h _ _ ha.choose_spec

theorem Disc.tuple [Inhabited B] [Finite ι] {f : A → ι → B}
    (h : ∀ i, Disc R (fun a => f a i)) : Disc R f := by
  classical
  letI := Fintype.ofFinite ι
  have hs (s : Finset ι) : Disc R (fun a i => if i ∈ s then f a i else default) := by
    induction s using Finset.induction_on with
    | empty => simpa using Disc.const R (fun _ : ι => (default : B))
    | insert i s _ ih =>
      apply ((h i).zip ih (fun b g j => if j = i then b else g j)).congr
      intro a
      funext j
      by_cases he : j = i <;> simp [he]
  simpa using hs Finset.univ

namespace Family
variable {p : A → ι → ℝ[X]} {f : A → ℝ[X]}

theorem listProd (hp : ∀ i, Family R (fun a => p a i)) (l : List ι) :
    Family R (fun a => (l.map (p a)).prod) := by
  induction l with
  | nil => simpa using one R
  | cons i l ih => simpa using (hp i).mul ih

theorem prod (hp : ∀ i, Family R (fun a => p a i)) (s : Finset ι) :
    Family R (fun a => ∏ i ∈ s, p a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one R
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hp i).mul ih

variable [Fintype ι]

theorem rootPatterns (hf : Family R f) (hp : ∀ i, Family R (fun a => p a i)) :
    Disc R (fun a (s : ι → ℤ) =>
      ∃ x ∈ (f a).roots.toFinset, ∀ i, sgn ((p a i).eval x) = s i) := by
  let L := {l : List ι // l.length ≤ 2 * Fintype.card ι}
  letI : Finite L := List.finite_length_le ι (2 * Fintype.card ι)
  have h : Disc R (fun a (l : L) => twice (f a) (l.val.map (p a)).prod) :=
    Disc.tuple (fun l => hf.query (listProd hp l.val))
  apply h.factor
  intro a b he
  funext s
  exact propext (sign_determination_twice (f := f a) (g := f b) (p := p a) (q := p b)
    (fun l hl => congrFun he ⟨l,hl⟩) s)

theorem patterns (hp : ∀ i, Family R (fun a => p a i)) :
    Disc R (fun a (s : ι → ℤ) => ∃ x : ℝ, ∀ i, sgn ((p a i).eval x) = s i) := by
  have hf : Family R (fun a => signProduct (p a)) :=
    prod (p := fun a i => if p a i = 0 then 1 else p a i)
      (fun i => ite (hp i).isZero (one R) (hp i)) Finset.univ
  have hr := (hf.rootPatterns hp).zip (hf.deriv.rootPatterns hp) Prod.mk
  have ht : Disc R (fun a i => topSign (p a i)) := Disc.tuple (fun i => (hp i).top)
  have hb : Disc R (fun a i => botSign (p a i)) := Disc.tuple (fun i => (hp i).bot)
  apply (hr.zip (ht.zip hb Prod.mk) (fun u v s =>
    u.1 s ∨ u.2 s ∨ (∀ i, v.1 i = s i) ∨ (∀ i, v.2 i = s i))).congr
  intro a
  funext s
  exact propext (realizes_iff_samples (p a) s).symm

end Family
end
end PlanarHgas.QE
