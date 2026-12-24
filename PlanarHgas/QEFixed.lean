import PlanarHgas.QEWitness
import PlanarHgas.QEFactor
import PlanarHgas.QERay

/-!
# Fixed-degree semialgebraicity

The input functions can be any piecewise rational functions of the
parameters. The same proof therefore applies to real coefficient space
and to the integer numerators and denominators used by the binary parser.
-/
namespace PlanarHgas.QE
open Polynomial
noncomputable section
variable {A : Type} {R : Subring (A → ℝ)} {d : ℕ}
  {a b : A → Fin (d+1) → ℝ}

theorem disc_witness (m : Question) (ha : ∀ i, Regular R (fun t => a t i))
    (hb : ∀ i, Regular R (fun t => b t i)) :
    Disc R (fun t => hasWitness m (a t) (b t)) := by
  let n := (d+3)/2
  let S := extendComplexVec R (WitnessIndex n)
  have hu := readPoly_family R n false
  have hw := readPoly_family R n true
  have ha' (i) : Regular S (fun t => a t.1 i) :=
    (ha i).pullback Prod.fst (fun p => extendComplexVec_fst _ p.property)
  have hb' (i) : Regular S (fun t => b t.1 i) :=
    (hb i).pullback Prod.fst (fun p => extendComplexVec_fst _ p.property)
  have hf := projects.factor_witness ha' hb' hu hw
  have hs := (regular_factorSign ha' hb' hw).sign.map m.accept
  exact projects.exists_complex_vec (hf.zip hs And)

theorem disc_decision (m : Question) (hd : 0 < d)
    (ha : ∀ i, Regular R (fun t => a t i)) (hb : ∀ i, Regular R (fun t => b t i)) :
    Disc R (fun t => m.holds (field (dense d (a t)) (dense d (b t)))) := by
  have hr : Disc R (fun t =>
      (∃ θ, angular (dense d (a t)) (dense d (b t)) θ = 0) ∧
      m.holds (field (dense d (a t)) (dense d (b t)))) := by
    cases m with
    | gas => exact disc_ray_gas projects hd ha hb
    | stable => exact disc_ray_lyapunov projects hd ha hb
    | centre => exact disc_ray_centre hd
  have ht := (disc_no_ray projects ha hb).zip (disc_witness m ha hb) And
  apply (hr.zip ht Or).congr
  intro t
  apply propext
  by_cases h : ∃ θ, angular (dense d (a t)) (dense d (b t)) θ = 0
  · have hn := mt not_exists.mpr (not_not.mpr h)
    simp [h,hn]
  · have hn := not_exists.mp h
    have ho : Odd d := d.even_or_odd.resolve_left (fun he => h (dense_even_ray he _ _))
    rw [iff_false_intro h,false_and,false_or,and_iff_right hn]
    exact (rotating_witness m ho (a t) (b t) hn).symm

end
end PlanarHgas.QE
