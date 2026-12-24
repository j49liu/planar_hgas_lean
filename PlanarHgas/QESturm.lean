import PlanarHgas.QEDegree
import PlanarHgas.SturmCount

/-! Parametric polynomial division and Sturm queries. Each cancellation
and each recursion has a uniform degree bound, even when specialization
causes a leading coefficient to vanish. -/
namespace PlanarHgas.QE.Family
open Polynomial Sturm
noncomputable section
variable {A : Type} {R : Subring (A → ℝ)} {p q : A → ℝ[X]}

private def drop (p q : ℝ[X]) :=
  p - C (p.leadingCoeff / q.leadingCoeff) * X^(p.natDegree - q.natDegree) * q

private theorem drop_lt {u v : ℝ[X]} (hu : u ≠ 0) (hv : v ≠ 0)
    (hle : v.natDegree ≤ u.natDegree) : (drop u v).degree < u.degree := by
  have hq := div_ne_zero (leadingCoeff_ne_zero.mpr hu) (leadingCoeff_ne_zero.mpr hv)
  have hm := mul_ne_zero (C_ne_zero.mpr hq)
    (pow_ne_zero (u.natDegree - v.natDegree) (X_ne_zero (R := ℝ)))
  apply degree_sub_lt _ hu
  · rw [leadingCoeff_mul,leadingCoeff_C_mul_X_pow,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hv)]
  · rw [degree_eq_natDegree hu,degree_eq_natDegree (mul_ne_zero hm hv),
      natDegree_mul hm hv,natDegree_C_mul_X_pow _ _ hq,Nat.sub_add_cancel hle]

private theorem drop_family (hp : Family R p) (hq : Family R q) :
    Family R (fun a => drop (p a) (q a)) := by
  let k := fun a => (p a).natDegree - (q a).natDegree
  have hk : Disc R k := hp.degree.zip hq.degree (· - ·)
  have hx : Family R (fun a => X ^ k a) := by
    obtain ⟨n,hn⟩ := hp.bound
    refine ⟨⟨n,fun a => ?_⟩,fun i => ?_⟩
    · rw [natDegree_X_pow]
      exact (Nat.sub_le _ _).trans (hn a)
    · exact hk.index (v := fun j _ => (X^j : ℝ[X]).coeff i)
        (fun j => (Xpow R j).coeff i)
  exact hp.sub (((constant (hp.lead.div hq.lead)).mul hx).mul hq)

private theorem mod_aux (hp : Family R p) (hq : Family R q) {n : ℕ}
    (hn : ∀ a, p a ≠ 0 → (p a).natDegree < n) :
    Family R (fun a => p a % q a) := by
  classical
  induction n generalizing p with
  | zero =>
    have he (a) : p a = 0 := by
      by_contra h
      exact (Nat.not_lt_zero _ (hn a h))
    simpa [he] using zero R
  | succ n ih =>
    let stop := fun a => p a = 0 ∨ q a = 0 ∨ (p a).natDegree < (q a).natDegree
    have hs : Disc R stop := hp.isZero.zip
      (hq.isZero.zip (hp.degree.zip hq.degree (· < ·)) Or) Or
    let next := fun a => if stop a then 0 else drop (p a) (q a)
    have hf : Family R next := ite hs (zero R) (drop_family hp hq)
    have hnext (a) (ha : next a ≠ 0) : (next a).natDegree < n := by
      unfold next at ha ⊢
      split at ha
      · contradiction
      rename_i h
      rw [if_neg h]
      obtain ⟨hu,hv,hd⟩ := not_or.mp h |>.imp_right not_or.mp
      exact (natDegree_lt_natDegree ha (drop_lt hu hv (le_of_not_gt hd))).trans_le
        (Nat.le_of_lt_succ (hn a hu))
    apply (ite hs hp (ih hf hnext)).congr
    intro a
    dsimp only [next]
    by_cases h : stop a
    · rw [if_pos h]
      rcases h with he|he|he
      · simp [he]
      · simp [he]
      · have hv : q a ≠ 0 := by rintro hz; simp [hz] at he
        exact ((Polynomial.mod_eq_self_iff hv).mpr (degree_lt_degree he)).symm
    · rw [if_neg h,if_neg h]
      symm
      apply Polynomial.mod_eq_of_dvd_sub
      rw [drop,sub_sub_cancel]
      exact dvd_mul_left _ _

theorem mod (hp : Family R p) (hq : Family R q) :
    Family R (fun a => p a % q a) := by
  obtain ⟨n,hn⟩ := hp.bound
  exact mod_aux hp hq (n := n+1) (fun a _ => Nat.lt_succ_of_le (hn a))

theorem endpoint (hp : Family R p) (hq : Family R q) :
    Disc R (fun a => boundary (p a) (q a)) :=
  (hp.top.zip hq.top (· * ·)).zip (hp.bot.zip hq.bot (· * ·)) (· - ·)

theorem queryLoop (hp : Family R p) (hq : Family R q) (k : ℕ) :
    Disc R (fun a => loop k (p a) (q a)) := by
  classical
  induction k generalizing p q with
  | zero => simp only [loop]; exact .const _ _
  | succ k ih =>
    simp only [loop]
    exact Disc.ite hq.isZero (.const _ _) ((hp.endpoint hq).zip (ih hq (hp.mod hq)) (· - ·))

theorem query (hp : Family R p) (hq : Family R q) :
    Disc R (fun a => twice (p a) (q a)) := by
  have ht := hp.deriv.mul hq
  exact ht.degree.bind (fun k a => loop (k+1) (p a) (derivative (p a)*q a))
    (fun k => hp.queryLoop ht (k+1))

end
end PlanarHgas.QE.Family
