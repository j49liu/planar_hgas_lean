import PlanarHgas.FOTape

/-! Verify a modular product by reading the bits of the first factor
from high to low. The outer register sequence holds the remainder at
block boundaries. Each inner sequence certifies one block. -/

namespace PlanarHgas.Circuits.FO.Tape

def state (x y m i : ℕ) := (x / 2^i * y) % m

def reduce (n r m : ℕ) := r < m ∧ (n = r ∨ n = r+m ∨ n = r+m+m)

def step (x y m i r q : ℕ) :=
  (x.testBit i = true → reduce (q+q+y) r m) ∧
  (¬ x.testBit i = true → reduce (q+q) r m)

def segment (x y m i r q t : ℕ) :=
  let w := width m
  cell t 0 w = r ∧ cell t (w*w) w = q ∧
  ∀ j ≤ w, j < w → step x y m (i+j) (cell t (j*w) w) (cell t (j*w+w) w)

def block (x y m i r q : ℕ) := ∃ t, segment x y m i r q t

def sequence (x y m r t : ℕ) :=
  let w := width m
  cell t 0 w = r ∧
  ∀ j ≤ x.size, (x.size ≤ j*w → cell t (j*w) w = 0) ∧
    (j*w < x.size → block x y m (j*w) (cell t (j*w) w) (cell t (j*w+w) w))

private theorem reduce_iff {n m : ℕ} (hn : n < m+m+m) (r : ℕ) :
    reduce n r m ↔ r = n % m := by
  have ht := Nat.mod_lt n (show 0 < m by omega)
  unfold reduce
  by_cases h₀ : n < m
  · rw [Nat.mod_eq_of_lt h₀]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : n ≥ m)]
  by_cases h₁ : n-m < m
  · rw [Nat.mod_eq_of_lt h₁]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : n-m ≥ m),Nat.mod_eq_of_lt (by omega : n-m-m < m)]
  omega

private theorem step_iff (x : ℕ) {y m : ℕ} (hy : y < m) (i r : ℕ) :
    step x y m i r (state x y m (i+1)) ↔ r = state x y m i := by
  have he : x / 2 ^ i =
      x / 2 ^ (i+1) + x / 2 ^ (i+1) + (x.testBit i).toNat := by
    rw [Nat.toNat_testBit,pow_succ,← Nat.div_div_eq_div_mul]
    omega
  have hs : state x y m i =
      (state x y m (i+1) + state x y m (i+1) + (x.testBit i).toNat * y) % m := by
    unfold state
    rw [he,add_mul,add_mul]
    generalize x / 2 ^ (i+1) * y = a
    rw [Nat.add_mod (a+a),Nat.add_mod (a%m+a%m),Nat.add_mod a a m]
  have hm : state x y m (i+1) < m := Nat.mod_lt _ (by omega)
  rw [hs]
  unfold step
  cases x.testBit i
  · simp only [Bool.false_eq_true,false_implies,not_false_eq_true,true_implies,
      true_and,Bool.toNat_false,zero_mul,add_zero]
    exact reduce_iff (by omega) r
  · simp only [not_true_eq_false,false_implies,true_implies,and_true,
      Bool.toNat_true,one_mul]
    exact reduce_iff (by omega) r

theorem block_short {x y m i r q : ℕ} (h : block x y m i r q) :
    ∃ t ≤ 2^(64*(m+1)), segment x y m i r q t := by
  obtain ⟨t,h₁,h₂,h₃⟩ := h
  let w := width m
  have hw : w*w+w+w ≤ 64*(m+1) := bound m
  have he (k : ℕ) (hk : k ≤ w*w+w) :
      cell (t % 2^(64*(m+1))) k w = cell t k w := cell_trunc _ _ _ _ (by omega)
  refine ⟨t % 2^(64*(m+1)),(Nat.mod_lt _ (by positivity)).le,?_,?_,?_⟩
  · exact (he 0 (by omega)).trans h₁
  · exact (he (w*w) (by omega)).trans h₂
  · intro j hj hj'
    have : j*w ≤ w*w := Nat.mul_le_mul_right w hj
    change step _ _ _ _ (cell _ (j*w) w) (cell _ (j*w+w) w)
    rw [he (j*w) (by omega),he (j*w+w) (by omega)]
    exact h₃ j hj hj'

private theorem block_iff (x : ℕ) {y m : ℕ} (hy : y < m) (i r : ℕ) :
    block x y m i r (state x y m (i+width m)) ↔ r = state x y m i := by
  let w := width m
  have hw := width_pos m
  constructor
  · rintro ⟨t,h₁,h₂,h₃⟩
    have he (j : ℕ) (hj : j ≤ w) : cell t (j*w) w = state x y m (i+j) := by
      induction hj using Nat.decreasingInduction with
      | of_succ j hj ih =>
        have h := h₃ j hj.le hj
        rw [Nat.succ_mul] at ih
        rw [ih] at h
        exact (step_iff x hy (i+j) _).mp h
      | self => exact h₂
    simpa [w,h₁] using he 0 (by omega)
  · intro hr
    let f (j : ℕ) := if j ≤ w then state x y m (i+j) else 0
    have hf (j : ℕ) : f j < 2^w := by
      unfold f
      split
      · exact lt_trans (Nat.mod_lt _ (by omega : 0 < m)) (width_ge m)
      · positivity
    obtain ⟨t,_,ht⟩ := pack hw ((w+1)*w) f hf (by
      intro j hj
      have ht := le_of_mul_le_mul_right hj hw
      exact if_neg (by omega))
    have he (j : ℕ) (hj : j ≤ w) : cell t (j*w) w = state x y m (i+j) :=
      (ht j).trans (if_pos hj)
    refine ⟨t,?_,he w le_rfl,?_⟩
    · simpa [hr] using he 0 (by omega)
    · intro j hj hj'
      change step _ _ _ _ (cell _ (j*w) w) (cell _ (j*w+w) w)
      rw [← Nat.succ_mul,he _ hj,he _ hj']
      exact (step_iff x hy (i+j) _).mpr rfl

private theorem state_zero {x y m i : ℕ} (hi : x.size ≤ i) : state x y m i = 0 := by
  simp [state,Nat.div_eq_of_lt (Nat.size_le.mp hi)]

theorem sequence_sound {x y m r t : ℕ} (hy : y < m) (h : sequence x y m r t) :
    r = (x*y)%m := by
  obtain ⟨h₁,h₂⟩ := h
  let w := width m
  have hw := width_pos m
  have he (j : ℕ) (hj : j ≤ x.size) : cell t (j*w) w = state x y m (j*w) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      have hle : x.size ≤ x.size*w := Nat.le_mul_of_pos_right _ hw
      exact ((h₂ _ le_rfl).1 hle).trans (state_zero hle).symm
    | of_succ j hj ih =>
      rcases le_or_gt x.size (j*w) with h|h
      · exact ((h₂ j hj.le).1 h).trans (state_zero h).symm
      · have hb := (h₂ j hj.le).2 h
        rw [Nat.succ_mul] at ih
        rw [ih] at hb
        exact (block_iff x hy _ _).mp hb
  simpa [w,h₁,state] using he 0 (by omega)

theorem sequence_complete (x : ℕ) {y m : ℕ} (hy : y < m) :
    ∃ t ≤ 2^(x.size + 64*(m+1)), sequence x y m ((x*y)%m) t := by
  let w := width m
  obtain ⟨t,ht,he⟩ := pack (width_pos m) x.size (fun j => state x y m (j*w))
    (fun _ => lt_trans (Nat.mod_lt _ (by omega : 0 < m)) (width_ge m))
    (fun _ h => state_zero h)
  have := bound m
  refine ⟨t,ht.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_,?_⟩
  · simpa [state] using he 0
  · intro j _
    refine ⟨fun h => (he j).trans (state_zero h),fun _ => ?_⟩
    change block _ _ _ _ (cell _ (j*w) w) (cell _ (j*w+w) w)
    rw [← Nat.succ_mul,he,he,Nat.succ_mul]
    exact (block_iff x hy _ _).mpr rfl

end PlanarHgas.Circuits.FO.Tape
