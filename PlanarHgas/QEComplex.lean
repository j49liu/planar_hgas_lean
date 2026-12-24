import PlanarHgas.QEScalar
import PlanarHgas.QEDegree
import PlanarHgas.Factorization

/-!
# Complex scalars and polynomial families in sign tests

Real and imaginary coordinates are piecewise rational functions. A uniform
degree bound makes coefficient comparison finite, even on parameters where
the degree drops or the entire polynomial vanishes.
-/

namespace PlanarHgas.QE
open Polynomial
open scoped ComplexConjugate
noncomputable section

variable {A ι : Type} {R : Subring (A → ℝ)}

def CRegular (R : Subring (A → ℝ)) (z : A → ℂ) :=
  Regular R (fun a => (z a).re) ∧ Regular R (fun a => (z a).im)

namespace CRegular

variable {z w : A → ℂ}

theorem congr (hz : CRegular R z) {w : A → ℂ} (h : ∀ a, z a = w a) : CRegular R w :=
  funext h ▸ hz

theorem ofReal {f : A → ℝ} (hf : Regular R f) : CRegular R (fun a => (f a : ℂ)) :=
  ⟨hf,Regular.zero R⟩

theorem zero (R : Subring (A → ℝ)) : CRegular R (fun _ => 0) :=
  ⟨Regular.zero R,Regular.zero R⟩

theorem one (R : Subring (A → ℝ)) : CRegular R (fun _ => 1) :=
  ⟨Regular.one R,Regular.zero R⟩

theorem add (hz : CRegular R z) (hw : CRegular R w) :
    CRegular R (fun a => z a + w a) :=
  ⟨hz.1.add hw.1,hz.2.add hw.2⟩

theorem neg (hz : CRegular R z) : CRegular R (fun a => -z a) :=
  ⟨hz.1.neg,hz.2.neg⟩

theorem sub (hz : CRegular R z) (hw : CRegular R w) :
    CRegular R (fun a => z a - w a) :=
  ⟨hz.1.sub hw.1,hz.2.sub hw.2⟩

theorem conjugate (hz : CRegular R z) : CRegular R (fun a => conj (z a)) :=
  ⟨hz.1,hz.2.neg⟩

theorem mul (hz : CRegular R z) (hw : CRegular R w) :
    CRegular R (fun a => z a * w a) :=
  ⟨(hz.1.mul hw.1).sub (hz.2.mul hw.2),(hz.1.mul hw.2).add (hz.2.mul hw.1)⟩

theorem pow (hz : CRegular R z) (k : ℕ) : CRegular R (fun a => z a ^ k) := by
  induction k with
  | zero => simpa using one R
  | succ k ih => simpa only [pow_succ] using ih.mul hz

theorem sum (s : Finset ι) (f : ι → A → ℂ) (h : ∀ i, CRegular R (f i)) :
    CRegular R (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero R
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem prod (s : Finset ι) (f : ι → A → ℂ) (h : ∀ i, CRegular R (f i)) :
    CRegular R (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one R
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem eqZero (hz : CRegular R z) : Disc R (fun a => z a = 0) := by
  apply (hz.1.eqZero.zip hz.2.eqZero And).congr
  intro a
  exact propext ⟨fun h => Complex.ext h.1 h.2,fun h => by simp [h]⟩

theorem eq (hz : CRegular R z) (hw : CRegular R w) : Disc R (fun a => z a = w a) :=
  (hz.sub hw).eqZero.congr (fun _ => propext sub_eq_zero)

end CRegular

structure CFamily (R : Subring (A → ℝ)) (p : A → ℂ[X]) : Prop where
  bound : ∃ n, ∀ a, (p a).natDegree ≤ n
  coeff : ∀ i, CRegular R (fun a => (p a).coeff i)

theorem Family.ofReal {p : A → ℝ[X]} (hp : Family R p) :
    CFamily R (fun a => (p a).map Complex.ofRealHom) := by
  obtain ⟨n,hn⟩ := hp.bound
  refine ⟨⟨n,fun a => natDegree_map_le.trans (hn a)⟩,fun i => ?_⟩
  simp only [coeff_map]
  exact CRegular.ofReal (hp.coeff i)

namespace CFamily
variable {p q : A → ℂ[X]}

theorem congr (hp : CFamily R p) {q : A → ℂ[X]} (h : ∀ a, p a = q a) : CFamily R q :=
  funext h ▸ hp

theorem constant {c : A → ℂ} (hc : CRegular R c) : CFamily R (fun a => C (c a)) := by
  refine ⟨⟨0,by simp⟩,fun i => ?_⟩
  by_cases h : i = 0
  · simpa [h] using hc
  · simpa [coeff_C,h,Ne.symm h] using CRegular.zero R

theorem zero (R : Subring (A → ℝ)) : CFamily R (fun _ => 0) := by
  simpa using constant (CRegular.zero R)

theorem one (R : Subring (A → ℝ)) : CFamily R (fun _ => 1) := by
  simpa using constant (CRegular.one R)

theorem Xpow (R : Subring (A → ℝ)) (k : ℕ) : CFamily R (fun _ => X^k) := by
  refine ⟨⟨k,by simp⟩,fun i => ?_⟩
  by_cases h : k = i
  · simpa [coeff_X_pow,h] using CRegular.one R
  · simpa [coeff_X_pow,h,Ne.symm h] using CRegular.zero R

theorem add (hp : CFamily R p) (hq : CFamily R q) : CFamily R (fun a => p a + q a) := by
  obtain ⟨n,hn⟩ := hp.bound
  obtain ⟨m,hm⟩ := hq.bound
  refine ⟨⟨max n m,fun a => natDegree_add_le _ _ |>.trans (max_le_max (hn a) (hm a))⟩,fun i => ?_⟩
  simpa using (hp.coeff i).add (hq.coeff i)

theorem neg (hp : CFamily R p) : CFamily R (fun a => -p a) :=
  ⟨by simpa using hp.bound, fun i => by simpa using (hp.coeff i).neg⟩

theorem sub (hp : CFamily R p) (hq : CFamily R q) : CFamily R (fun a => p a - q a) :=
  (hp.add hq.neg).congr (fun _ => (sub_eq_add_neg ..).symm)

theorem mul (hp : CFamily R p) (hq : CFamily R q) : CFamily R (fun a => p a * q a) := by
  obtain ⟨n,hn⟩ := hp.bound
  obtain ⟨m,hm⟩ := hq.bound
  refine ⟨⟨n + m,fun a => natDegree_mul_le.trans (Nat.add_le_add (hn a) (hm a))⟩,fun i => ?_⟩
  simp only [coeff_mul]
  exact CRegular.sum (Finset.antidiagonal i) (fun j a => (p a).coeff j.1 * (q a).coeff j.2)
    (fun j => (hp.coeff j.1).mul (hq.coeff j.2))

theorem conjugate (hp : CFamily R p) : CFamily R (fun a => coeffConj (p a)) := by
  refine ⟨by simpa only [coeffConj_degree] using hp.bound,fun i => ?_⟩
  simpa only [coeffConj,coeff_map] using (hp.coeff i).conjugate

theorem sum (s : Finset ι) (f : ι → A → ℂ[X]) (h : ∀ i, CFamily R (f i)) :
    CFamily R (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero R
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem prod (s : Finset ι) (f : ι → A → ℂ[X]) (h : ∀ i, CFamily R (f i)) :
    CFamily R (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one R
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem eval (hp : CFamily R p) {z : A → ℂ} (hz : CRegular R z) :
    CRegular R (fun a => (p a).eval (z a)) := by
  obtain ⟨n,hn⟩ := hp.bound
  exact (CRegular.sum (Finset.range (n+1)) (fun i a => (p a).coeff i * z a ^ i)
    (fun i => (hp.coeff i).mul (hz.pow i))).congr
      (fun a => (eval_eq_sum_range' (Nat.lt_succ_of_le (hn a)) (z a)).symm)

theorem degree (hp : CFamily R p) : Disc R (fun a => (p a).natDegree) := by
  obtain ⟨n,hn⟩ := hp.bound
  apply Disc.bounded hn
  intro k
  have h : Disc R (fun a => ∀ i : Fin (n+1), k < i.val → (p a).coeff i.val = 0) :=
    Disc.all (fun i => (hp.coeff i.val).eqZero.map (fun z => k < i.val → z))
  apply h.congr
  intro a
  apply propext
  constructor
  · intro h'
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    by_cases hi' : i ≤ n
    · exact h' ⟨i,Nat.lt_succ_of_le hi'⟩ hi
    exact coeff_eq_zero_of_natDegree_lt ((hn a).trans_lt (lt_of_not_ge hi'))
  · exact fun he i hi => coeff_eq_zero_of_natDegree_lt (he.trans_lt hi)

theorem lead (hp : CFamily R p) : CRegular R (fun a => (p a).leadingCoeff) :=
  ⟨hp.degree.index (v := fun i a => ((p a).coeff i).re) (fun i => (hp.coeff i).1),
    hp.degree.index (v := fun i a => ((p a).coeff i).im) (fun i => (hp.coeff i).2)⟩

theorem isZero (hp : CFamily R p) : Disc R (fun a => p a = 0) :=
  hp.lead.eqZero.congr (fun _ => propext leadingCoeff_eq_zero)

theorem eq (hp : CFamily R p) (hq : CFamily R q) : Disc R (fun a => p a = q a) :=
  (hp.sub hq).isZero.congr (fun _ => propext sub_eq_zero)

theorem monic (hp : CFamily R p) : Disc R (fun a => (p a).Monic) :=
  hp.lead.eq (CRegular.one R)

end CFamily
end
end PlanarHgas.QE
