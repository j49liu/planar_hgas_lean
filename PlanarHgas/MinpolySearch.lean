import PlanarHgas.RelationTrial
import PlanarHgas.ProductLabel

/-! A finite search for the minimal relation, followed by exact trace evaluation. -/
namespace PlanarHgas.TraceTest
open Polynomial DenseRat Slp.Emit

def seekFrom (s : Summand) (n τ : ℕ) : ℕ → ℕ → List ℤ
  | _,0 => []
  | d,k+1 => match trial s n τ d with
    | some a => a
    | none => seekFrom s n τ (d+1) k

theorem seekFrom_spec (s : Summand) (n τ : ℕ) {m : ℕ} (hm : ∃ a, trial s n τ m = some a)
    {d k : ℕ} (hd : d ≤ m) (hk : m < d + k) :
    ∃ i ≤ m, trial s n τ i = some (seekFrom s n τ d k) := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    rw [seekFrom]
    cases he : trial s n τ d with
    | some a => exact ⟨d,hd,he⟩
    | none =>
      have hne : d ≠ m := by
        rintro rfl
        simp [he] at hm
      exact ih (by omega) (by omega)

def recover (s : Summand) : List ℤ :=
  let n := deg (asRat s.2.1)
  seekFrom s n (bits s.2.1) 1 n

theorem recover_spec {s : Summand} {x : ℝ} (hx : (labelOf s).represents x) :
    intPoly (recover s) ≠ 0 ∧
    (intPoly (recover s)).natDegree = (minpoly ℚ x).natDegree ∧
    ((intPoly (recover s)).map (algebraMap ℤ ℝ)).eval x = 0 := by
  let n := deg (asRat s.2.1)
  have hn : (intPoly s.2.1).natDegree ≤ n := (deg_asRat _).ge
  have hd : (minpoly ℚ x).natDegree ≤ n := label_degree hx
  have h := trial_complete hx hn (bits_bound s.2.1) rfl
  obtain ⟨i,hi,ht⟩ := seekFrom_spec _ _ _ h
    (minpoly.natDegree_pos (RootLabel.algebraic hx).isIntegral : 1 ≤ _)
    (by omega : (minpoly ℚ x).natDegree < 1 + n)
  obtain ⟨ha,hdeg,he⟩ := trial_sound hx hn (bits_bound s.2.1) (hi.trans hd) ht
  refine ⟨ha,le_antisymm (hdeg.trans hi) ?_,he⟩
  have hdvd : minpoly ℚ x ∣ (intPoly (recover s)).map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd
    rw [← eval_map_algebraMap,Polynomial.map_map,← IsScalarTower.algebraMap_eq]
    exact he
  have hinj := FaithfulSMul.algebraMap_injective ℤ ℚ
  rw [← natDegree_map_eq_of_injective hinj (p := intPoly (recover s))]
  exact natDegree_le_of_dvd hdvd ((Polynomial.map_ne_zero_iff hinj).mpr ha)

def pairEval (s t : Summand) (k : ℕ) := listMean (recover (productLabel s t k))

theorem evaluations : Evaluates pairEval := by
  intro s t k x y hx hy
  have hz := productLabel_spec hx hy k
  obtain ⟨ha,hn,he⟩ := recover_spec hz
  exact listMean_spec ha (RootLabel.algebraic hz) he hn.le

def isZero (b : ℚ) (ts : List Summand) := zeroTest pairEval b ts

theorem isZero_spec (b : ℚ) (ts : List Summand) :
    isZero b ts = true ↔ (algInput b ts).hasValue 0 := zeroTest_spec evaluations b ts

end PlanarHgas.TraceTest
