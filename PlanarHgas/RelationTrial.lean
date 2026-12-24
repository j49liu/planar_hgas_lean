import PlanarHgas.LatticeStored
import PlanarHgas.RelationCandidate
import PlanarHgas.MinpolyBounds
import PlanarHgas.MinpolyLists
import PlanarHgas.TraceRows

/-! Searching for an exact integer relation at one trial degree. -/
namespace PlanarHgas.TraceTest
open DenseRat Lattice Polynomial

variable {s : Summand} {x : ℝ} {n τ d t : ℕ}

def searchBits (n τ t : ℕ) := evalBits n τ t + (n+t+2)

private theorem gap {u v : ℝ} (hd : d ≤ n) (hu : |u| ≤ 2^t)
    (he : |u - 2^searchBits n τ t * v| ≤ ((d:ℝ)+1) * 2^t) :
    |v| < 1 / 2^evalBits n τ t := by
  have hn : (d:ℝ) + 1 ≤ 2^n := by
    exact_mod_cast (Nat.succ_le_succ hd).trans Nat.lt_two_pow_self
  have hc : (d:ℝ) + 2 < 2^n * 2^2 := by linarith
  have hh : |2^searchBits n τ t * v| < 2^(n+t+2) := by
    calc
      _ ≤ |u| + |u - 2^searchBits n τ t * v| := by
        simpa only [sub_sub_cancel] using abs_sub u (u - 2^searchBits n τ t * v)
      _ ≤ 2^t + ((d:ℝ)+1) * 2^t := add_le_add hu he
      _ < _ := by
        rw [pow_add,pow_add]
        nlinarith [mul_lt_mul_of_pos_right hc (show (0:ℝ) < 2^t by positivity)]
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^searchBits n τ t), searchBits,pow_add] at hh
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2^(n+t+2))
  linarith

theorem small_zero (hx : (labelOf s).represents x) (hn : (intPoly s.2.1).natDegree ≤ n)
    (hp : ∀ i, |(intPoly s.2.1).coeff i| ≤ (2:ℤ)^τ)
    {c : Fin (d+1) → ℤ} (hd : d ≤ n)
    (hb : sqLen (code (weights s d (searchBits n τ t)) c) ≤ (2:ℚ)^t) :
    ((intPoly (List.ofFn c)).map (algebraMap ℤ ℝ)).eval x = 0 := by
  obtain ⟨hc,hu⟩ := small_coeff hb
  have he := weights_total_error hx (searchBits n τ t) c hc
  have h := gap hd (by exact_mod_cast hu) he
  by_contra hne
  exact (not_lt.mpr (eval_lower_bound hx hn hp ((ofFn_degree c).trans hd)
    (ofFn_bound hc) hne)) h

/-- Store the integer weights and the output coefficients once each. -/
def prepared (s : Summand) (d b : ℕ) : Vector ℤ (d+1) × Vector ℤ (d+1) :=
  let w := Vector.ofFn (weights s d b)
  let v := Stored.first (rows w.get) (2 * weightBits s d b + 1)
  (w,Vector.ofFn (decode v.get))

def trial (s : Summand) (n τ d : ℕ) : Option (List ℤ) :=
  let t := testBits n (τ + 2*n)
  let b := searchBits n τ t
  let p := prepared s d b
  if sqLen (code p.1.get p.2.get) ≤ (2:ℚ)^t then some (List.ofFn p.2.get) else none

theorem trial_eq (s : Summand) (n τ d : ℕ) :
    trial s n τ d =
      let t := testBits n (τ + 2*n)
      let b := searchBits n τ t
      let c := candidate s d b
      if sqLen (code (weights s d b) c) ≤ (2:ℚ)^t then some (List.ofFn c) else none := by
  simp only [trial,prepared,Stored.lookup,Stored.first_get,candidate]

theorem trial_sound (hx : (labelOf s).represents x) (hn : (intPoly s.2.1).natDegree ≤ n)
    (hp : ∀ i, |(intPoly s.2.1).coeff i| ≤ (2:ℤ)^τ) (hd : d ≤ n)
    {a : List ℤ} (ht : trial s n τ d = some a) :
    intPoly a ≠ 0 ∧ (intPoly a).natDegree ≤ d ∧
      ((intPoly a).map (algebraMap ℤ ℝ)).eval x = 0 := by
  rw [trial_eq] at ht
  dsimp only at ht
  split at ht
  · rename_i h
    cases ht
    exact ⟨ofFn_ne (candidate_spec hx d _).1,ofFn_degree _,small_zero hx hn hp hd h⟩
  · contradiction

theorem trial_complete (hx : (labelOf s).represents x) (hn : (intPoly s.2.1).natDegree ≤ n)
    (hp : ∀ i, |(intPoly s.2.1).coeff i| ≤ (2:ℤ)^τ)
    (hd : d = (minpoly ℚ x).natDegree) :
    ∃ a, trial s n τ d = some a := by
  obtain ⟨G,_,hdeg,_,hroot,hc⟩ := primitive_minpoly hx hn hp
  have hdn : d ≤ n := by
    rw [hd]
    exact (label_degree hx).trans (by rw [deg_asRat]; exact hn)
  let c := fun i : Fin (d+1) => G.coeff i.val
  have hpoly : intPoly (List.ofFn c) = G := ofFn_intPoly G (hdeg.trans hd.symm).le
  have hne : c ≠ 0 := by
    intro he
    have hG : G = 0 := by
      ext i
      by_cases hi : i < d+1
      · exact (congrFun he ⟨i,hi⟩).trans (coeff_zero i).symm
      · rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_zero]
    have hg : 0 < G.natDegree := hdeg.symm ▸ minpoly.natDegree_pos (RootLabel.algebraic hx).isIntegral
    simp [hG] at hg
  have ht := candidate_bound hx hdn (searchBits n τ (testBits n (τ + 2*n))) hne
    (fun i => hc i.val) (by rw [hpoly]; exact hroot)
  rw [trial_eq]
  dsimp only
  rw [if_pos ht]
  exact ⟨_,rfl⟩

end PlanarHgas.TraceTest
