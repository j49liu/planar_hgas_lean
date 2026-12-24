import PlanarHgas.LatticePotential
import PlanarHgas.LatticeSpan
import PlanarHgas.LatticeReduced

/-! An executable lattice reduction with an explicit exchange budget.
Each exchange reduces the product of squared prefix volumes by a factor
of at least four thirds. Three exchanges more than halve it. -/
namespace PlanarHgas.Lattice
variable {m : ℕ}

def step (xs : List (Vec m)) : Option (List (Vec m)) :=
  match seek [] xs with
  | none => none
  | some (p,x,y,t) => some (p ++ replace p x y :: x :: t)

theorem step_none {xs : List (Vec m)} (h : step xs = none) : Reduced xs := by
  cases he : seek [] xs with
  | none => exact seek_none he
  | some w => simp [step,he] at h

theorem step_decomp {xs ys : List (Vec m)} (h : step xs = some ys) :
    ∃ p x y t, xs = p ++ x :: y :: t ∧ ys = p ++ replace p x y :: x :: t ∧
      dropTest p x y = true := by
  cases he : seek [] xs with
  | none => simp [step,he] at h
  | some w =>
    obtain ⟨p,x,y,t⟩ := w
    obtain ⟨hd,ht⟩ := seek_spec he
    simp only [step,he,Option.some.injEq] at h
    exact ⟨_,_,_,_,hd,h.symm,ht⟩

theorem step_spec {xs ys : List (Vec m)} (h : step xs = some ys) :
    ys.length = xs.length ∧ lattice ys = lattice xs ∧ gram ys = gram xs ∧
      potential ys ≤ 3/4 * potential xs := by
  obtain ⟨p,x,y,t,rfl,rfl,hd⟩ := step_decomp h
  exact ⟨by simp,lattice_replace p t x y,gram_replace p t x y,potential_decrease hd t⟩

def run : ℕ → List (Vec m) → List (Vec m)
  | 0,xs => xs
  | k+1,xs => match step xs with
    | none => xs
    | some ys => run k ys

theorem run_spec {xs : List (Vec m)} (hi : ∀ x ∈ xs, Integral x) (hg : 0 < gram xs)
    {k : ℕ} (hu : potential xs < (4/3)^k) :
    let ys := run k xs
    ys.length = xs.length ∧ lattice ys = lattice xs ∧ gram ys = gram xs ∧ Reduced ys := by
  induction k generalizing xs with
  | zero =>
    rw [pow_zero] at hu
    exact ((potential_lower hi hg).not_gt hu).elim
  | succ k ih =>
    rw [run]
    cases he : step xs with
    | none => exact ⟨rfl,rfl,rfl,step_none he⟩
    | some zs =>
      obtain ⟨hn,hl,hg',hp⟩ := step_spec he
      rw [pow_succ] at hu
      have ht : potential zs < (4/3)^k := by linarith
      obtain ⟨hn',hl',he',hr⟩ := ih (integral_of_lattice_eq hi hl) (hg'.symm ▸ hg) ht
      exact ⟨hn'.trans hn,hl'.trans hl,he'.trans hg',hr⟩

def budget (n b : ℕ) := 3 * (b*n*n+1)

theorem budget_spec {xs : List (Vec m)} {b : ℕ} (hb : ∀ x ∈ xs, sqLen x ≤ (2:ℚ)^b) :
    potential xs < (4/3)^budget xs.length b := by
  refine (potential_upper hb).trans_lt ?_
  rw [budget,pow_mul (4/3 : ℚ)]
  refine lt_of_lt_of_le (pow_lt_pow_right₀ (by norm_num : (1:ℚ) < 2) (Nat.lt_succ_self _)) ?_
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

def short (xs : List (Vec m)) (b : ℕ) : Vec m :=
  (run (budget xs.length b) xs).headD 0

theorem short_spec {xs : List (Vec m)} {b : ℕ} (hne : xs ≠ [])
    (hi : ∀ x ∈ xs, Integral x) (hl : LinearIndependent ℚ xs.get)
    (hb : ∀ x ∈ xs, sqLen x ≤ (2:ℚ)^b) :
    short xs b ∈ lattice xs ∧ short xs b ≠ 0 ∧
      ∀ v ∈ lattice xs, v ≠ 0 → sqLen (short xs b) ≤ (2:ℚ)^xs.length * sqLen v := by
  have hg := gram_pos_of_independent hl
  obtain ⟨hn,he,hg',hr⟩ := run_spec hi hg (budget_spec hb)
  unfold short
  generalize run (budget xs.length b) xs = ys at hn he hg' hr ⊢
  cases ys with
  | nil => exact (hne (List.length_eq_zero_iff.mp hn.symm)).elim
  | cons y ys =>
    have hp : 0 < gram (y::ys) := hg'.symm ▸ hg
    refine ⟨he ▸ lattice_mem List.mem_cons_self,?_,?_⟩
    · change y ≠ 0
      rw [gram_cons] at hp
      exact mt sqLen_eq_zero.mpr (pos_of_mul_pos_left hp (gram_nonneg _)).ne'
    · intro v hv hv'
      rw [← hn]
      exact reduced_short hp hr (he.symm ▸ hv) hv'

end PlanarHgas.Lattice
