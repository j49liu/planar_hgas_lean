import PlanarHgas.QEFamily
import PlanarHgas.SturmJumps

/-! Determining the degree and signs at infinity by finitely many
parameter tests. -/
namespace PlanarHgas.QE
open Polynomial Sturm
noncomputable section
variable {A : Type} {R : Subring (A → ℝ)}

theorem Disc.index {k : A → ℕ} (hk : Disc R k) {v : ℕ → A → ℝ}
    (h : ∀ i, Regular R (v i)) : Regular R (fun a => v (k a) a) :=
  hk.bindPiece (Q := fun u => ∃ p q : R, u = fun a => p.val a / q.val a) v h

theorem Disc.bounded {k : A → ℕ} {n : ℕ} (hn : ∀ a, k a ≤ n)
    (h : ∀ i, Disc R (fun a => k a ≤ i)) : Disc R k := by
  have hmin (i : ℕ) : Disc R (fun a => min (k a) i) := by
    induction i with
    | zero => simpa using Disc.const R (0:ℕ)
    | succ i ih =>
      apply (Disc.ite (h i) ih (.const _ (i+1))).congr
      intro a
      dsimp only
      split <;> omega
  exact (hmin n).congr (fun a => min_eq_left (hn a))

namespace Family
variable {p q : A → ℝ[X]}

theorem ite {b : A → Prop} [DecidablePred b] (hb : Disc R b)
    (hp : Family R p) (hq : Family R q) :
    Family R (fun a => if b a then p a else q a) := by
  obtain ⟨n,hn⟩ := hp.bound
  obtain ⟨m,hm⟩ := hq.bound
  refine ⟨⟨max n m,fun a => ?_⟩,fun i => ?_⟩
  · split
    · exact (hn a).trans (le_max_left ..)
    · exact (hm a).trans (le_max_right ..)
  · apply (Regular.ite hb (hp.coeff i) (hq.coeff i)).congr
    intro a
    split <;> rfl

theorem degree (hp : Family R p) : Disc R (fun a => (p a).natDegree) := by
  obtain ⟨n,hn⟩ := hp.bound
  apply Disc.bounded hn
  intro k
  have h : Disc R (fun a => ∀ i : Fin (n+1), k < i.val → (p a).coeff i.val = 0) := by
    exact Disc.all (fun i => (hp.coeff i.val).eqZero.map (fun z => k < i.val → z))
  apply h.congr
  intro a
  apply propext
  constructor
  · intro hh
    by_contra! he
    have he' : p a ≠ 0 := by rintro hz; simp [hz] at he
    exact leadingCoeff_ne_zero.mpr he' (hh ⟨_,Nat.lt_succ_of_le (hn a)⟩ he)
  · exact fun he i hi => coeff_eq_zero_of_natDegree_lt (he.trans_lt hi)

theorem lead (hp : Family R p) : Regular R (fun a => (p a).leadingCoeff) :=
  hp.degree.index (v := fun i a => (p a).coeff i) hp.coeff

theorem isZero (hp : Family R p) : Disc R (fun a => p a = 0) :=
  hp.lead.eqZero.congr (fun _ => propext leadingCoeff_eq_zero)

theorem top (hp : Family R p) : Disc R (fun a => topSign (p a)) :=
  hp.lead.sign

theorem bot (hp : Family R p) : Disc R (fun a => botSign (p a)) := by
  apply (hp.lead.sign.zip hp.degree (fun s k => s * sgn (-1)^k)).congr
  intro a
  simp only [botSign,sgn_mul,sgn_pow]

end Family
end
end PlanarHgas.QE
