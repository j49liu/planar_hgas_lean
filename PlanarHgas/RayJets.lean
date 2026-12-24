import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith

/-! A finite derivative criterion for the local bound used in Section 9.
At order n, when all lower derivatives vanish and the denominator still
vanishes, the two leading signs of the numerator must be nonpositive. -/

namespace PlanarHgas.RayTest
open Filter Topology Polynomial

def LocalBound (f g : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 a, f t ≤ C * |g t|

noncomputable def jet (p : ℝ[X]) (a : ℝ) (n : ℕ) : ℝ := (derivative^[n] p).eval a

def JetTest (p q : ℝ[X]) (a : ℝ) (n : ℕ) : Prop :=
  (∀ j < n, jet p a j = 0) → (∀ j ≤ n, jet q a j = 0) →
    jet p a n ≤ 0 ∧ (-1)^n * jet p a n ≤ 0

variable {p q : ℝ[X]} {a : ℝ} {n : ℕ}

private theorem jet_eq (p : ℝ[X]) (a : ℝ) (n : ℕ) :
    jet p a n = (n.factorial : ℝ) * (taylor a p).coeff n := by
  rw [jet, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul,
    taylor_coeff]

private theorem factor (h : ∀ j < n, jet p a j = 0) :
    ∃ u : ℝ → ℝ, Continuous u ∧ jet p a n = (n.factorial : ℝ) * u a ∧
      ∀ y, p.eval y = (y-a)^n * u y := by
  have hd : X^n ∣ taylor a p := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    have h0 := h j hj
    rw [jet_eq] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by positivity)
  obtain ⟨u,hu⟩ := hd
  refine ⟨fun y => u.eval (y-a), u.continuous.comp (continuous_id.sub continuous_const), ?_, ?_⟩
  · simp [jet_eq, hu, coeff_X_pow_mul', coeff_zero_eq_eval_zero]
  · intro y
    rw [← taylor_eval_sub a p y, hu, eval_mul, eval_pow, eval_X]

private theorem local_jet (h : LocalBound p.eval q.eval a) (n : ℕ) : JetTest p q a n := by
  intro hp hq
  obtain ⟨C,_,hb⟩ := h
  obtain ⟨u,hu,heu,hpu⟩ := factor hp
  obtain ⟨v,hv,hev,hqv⟩ := factor (p := q) (a := a) (n := n) (fun j hj => hq j hj.le)
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have hv0 : v a = 0 := (mul_eq_zero.mp (hev.symm.trans (hq n le_rfl))).resolve_left hfac.ne'
  have hcont : Continuous (fun y => C * |v y|) := continuous_const.mul hv.abs
  have hr : u a ≤ C * |v a| := by
    apply le_of_tendsto_of_tendsto
      (hu.continuousAt.continuousWithinAt (s := Set.Ioi a))
      (hcont.continuousAt.continuousWithinAt)
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    have hya : 0 < (y-a)^n := pow_pos (sub_pos.mpr hy') _
    rw [hpu, hqv, abs_mul, abs_of_pos hya, mul_left_comm C] at hy
    exact (mul_le_mul_iff_right₀ hya).mp hy
  have hl : (-1)^n * u a ≤ C * |v a| := by
    have hu' : Continuous (fun y => (-1)^n * u y) := continuous_const.mul hu
    apply le_of_tendsto_of_tendsto
      (hu'.continuousAt.continuousWithinAt (s := Set.Iio a))
      (hcont.continuousAt.continuousWithinAt)
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    have hay : 0 < (a-y)^n := pow_pos (sub_pos.mpr hy') _
    rw [hpu, hqv, abs_mul, abs_pow, abs_of_neg (sub_neg.mpr hy'), neg_sub,
      show y-a = (a-y)*(-1) by ring, mul_pow, mul_assoc, mul_left_comm C] at hy
    exact (mul_le_mul_iff_right₀ hay).mp hy
  rw [hv0, abs_zero, mul_zero] at hr hl
  rw [heu, mul_left_comm ((-1 : ℝ)^n)]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hfac.le hr, mul_nonpos_of_nonneg_of_nonpos hfac.le hl⟩

private theorem local_nonzero (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (hv0 : v a ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 a, |u t| ≤ C * |v t| := by
  let C := (|u a| + 1) / |v a|
  have h : |u a| < C * |v a| := by
    unfold C
    rw [div_mul_cancel₀ _ (abs_ne_zero.mpr hv0)]
    exact lt_add_one _
  refine ⟨C, by unfold C; positivity, ?_⟩
  have hc : Continuous (fun y => C * |v y|) := continuous_const.mul hv.abs
  exact (hu.abs.continuousAt.eventually_lt hc.continuousAt h).mono (fun _ ht => ht.le)

theorem local_iff_jets (p q : ℝ[X]) (a : ℝ) :
    LocalBound p.eval q.eval a ↔ ∀ n ≤ p.natDegree, JetTest p q a n := by
  classical
  refine ⟨fun h n _ => local_jet h n, ?_⟩
  intro h
  by_cases hp : p = 0
  · subst p
    exact ⟨0, le_rfl, by simp⟩
  have htop : jet p a p.natDegree ≠ 0 := by
    rw [jet_eq, coeff_taylor_natDegree]
    exact mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr hp)
  have hex : ∃ n, jet p a n ≠ 0 ∨ jet q a n ≠ 0 := ⟨_, Or.inl htop⟩
  let n := Nat.find hex
  have hn : n ≤ p.natDegree := Nat.find_min' hex (Or.inl htop)
  have hp' : ∀ j < n, jet p a j = 0 :=
    fun j hj => by_contradiction (fun he => Nat.find_min hex hj (Or.inl he))
  have hq' : ∀ j < n, jet q a j = 0 :=
    fun j hj => by_contradiction (fun he => Nat.find_min hex hj (Or.inr he))
  obtain ⟨u,hu,heu,hpu⟩ := factor hp'
  obtain ⟨v,hv,hev,hqv⟩ := factor hq'
  by_cases hq : jet q a n = 0
  · have hpn : jet p a n ≠ 0 := (Nat.find_spec hex).resolve_right (not_not.mpr hq)
    obtain ⟨hr,hl⟩ := h n hn hp' fun j hj => hj.eq_or_lt.elim (fun he => he.symm ▸ hq) (hq' j)
    have hneg := hr.lt_of_ne hpn
    have he : Even n := by
      rcases n.even_or_odd with he | ho
      · exact he
      rw [ho.neg_one_pow, neg_one_mul] at hl
      linarith
    have hneg' : u a < 0 := neg_of_mul_neg_right (heu.symm.trans_lt hneg) (by positivity)
    refine ⟨0,le_rfl,?_⟩
    filter_upwards [hu.continuousAt.eventually_lt continuousAt_const hneg'] with t ht
    rw [hpu, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (he.pow_nonneg _) ht.le
  · have hv0 : v a ≠ 0 := fun he => hq (by rw [hev, he, mul_zero])
    obtain ⟨C,hC,hb⟩ := local_nonzero u v hu hv hv0
    refine ⟨C,hC,?_⟩
    filter_upwards [hb] with t ht
    rw [hpu, hqv, abs_mul, mul_left_comm C]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _))

end PlanarHgas.RayTest
