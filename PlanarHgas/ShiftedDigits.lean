import PlanarHgas.ShiftedBlocks

/-! Arithmetic tests for the magnitude bits of u and v in Section 9.
The input appears only as a single bit or the conjunction of two bits.
All offset tests use order, addition, multiplication and BIT. -/

namespace PlanarHgas.FixedField.Shifted
open BitWords Counting Finset

/-- Read the one-based input bit i. -/
def on (w : Word) (i : ℕ) : Prop := ∃ j ≤ i, i = j+1 ∧ bitAt w j = true

private theorem on_iff {w : Word} {i : ℕ} (hi : 1 ≤ i) : on w i ↔ vote w i = 1 := by
  rw [vote,Bool.toNat_eq_one]
  constructor
  · rintro ⟨j,_,rfl,hj⟩
    exact hj
  · exact fun h => ⟨i-1,Nat.sub_le _ _,by omega,h⟩

def aPos (w : Word) (k y : ℕ) : Prop :=
  ∃ i ≤ w.length, 1 ≤ i ∧ on w i ∧ k * sigma w.length i = y

def bPos (w : Word) (k t y : ℕ) : Prop :=
  let n := w.length
  y < k*sigma n n ∨
  (k*sigma n n ≤ y ∧ y < k*(sigma n n+1) ∧ Position.midPos n k t y) ∨
  (k*(sigma n n+1) ≤ y ∧ ∃ i ≤ n, ∃ j ≤ n, 1 ≤ j ∧ j < i ∧ on w i ∧
    y + k*sigma n j = k*(sigma n i + sigma n n))

def aSquarePos (w : Word) (k y : ℕ) : Prop :=
  let n := w.length
  ∃ i ≤ n, ∃ j ≤ n, 1 ≤ i ∧ i ≤ j ∧ on w i ∧ on w j ∧
    k*(sigma n i + sigma n j) + (if i=j then 0 else 1) = y

def eSquarePos (n k y : ℕ) : Prop :=
  ∃ i ≤ n, ∃ j ≤ n, 1 ≤ i ∧ i ≤ j ∧
    y + k*(sigma n i + sigma n j) = k*(sigma n n + sigma n n) + (if i=j then 0 else 1)

theorem aPos_iff (w : Word) (y : ℕ) :
    aPos w (spacing w.length) y ↔ (A w).testBit y = true := by
  rw [A,a_testBit (by unfold spacing; omega) (vote_bound w)]
  constructor
  · rintro ⟨i,hi,hp,hv,he⟩
    exact ⟨i,mem_Icc.mpr ⟨hp,hi⟩,(on_iff hp).mp hv,he⟩
  · rintro ⟨i,hi,hv,he⟩
    obtain ⟨hp,hl⟩ := mem_Icc.mp hi
    exact ⟨i,hl,hp,(on_iff hp).mpr hv,he⟩

theorem ePos_iff (n y : ℕ) :
    Position.ePos n (spacing n) y ↔ (E n).testBit y = true := by
  rw [E,e_testBit n (by unfold spacing; omega)]
  have h (j : ℕ) (hj : j ≤ n) :
      spacing n * (sigma n n - sigma n j) = y ↔ y + spacing n * sigma n j = spacing n * sigma n n := by
    have he := Nat.mul_le_mul_left (spacing n) ((sigma_strictMono n).monotone hj)
    rw [Nat.mul_sub]
    omega
  constructor
  · rintro ⟨j,hj,hp,he⟩
    exact ⟨j,mem_Icc.mpr ⟨hp,hj⟩,(h j hj).mpr he⟩
  · rintro ⟨j,hj,he⟩
    obtain ⟨hp,hl⟩ := mem_Icc.mp hj
    exact ⟨j,hl,hp,(h j hl).mp he⟩

theorem bPos_iff (w : Word) (hn : 0 < w.length) (y : ℕ) :
    bPos w (spacing w.length) (threshold w.length-1) y ↔ (B w).testBit y = true := by
  let n := w.length
  let k := spacing n
  have ht : 0 < threshold n := by unfold threshold n; omega
  have ht' : threshold n < 2 ^ k :=
    (show threshold n ≤ n by unfold threshold n; omega).trans_lt (spacing_bound _)
  rw [B,b_testBit ht ht' (vote_bound w),bPos]
  by_cases ha : y < k*sigma n n
  · exact iff_of_true (Or.inl ha) (by rw [if_pos ha]; trivial)
  rw [if_neg ha,or_iff_right ha,and_iff_right (Nat.le_of_not_lt ha)]
  by_cases hb : y < k*(sigma n n+1)
  · rw [if_pos hb,or_iff_left (fun h => hb.not_ge h.1),and_iff_right hb]
    constructor
    · rintro ⟨i,_,he,h⟩
      rwa [he,Nat.add_sub_cancel_left]
    · intro h
      exact ⟨_,Nat.sub_le _ _,by change y = k*sigma n n + (y-k*sigma n n); omega,h⟩
  rw [if_neg hb,or_iff_right (fun h => hb h.1),and_iff_right (Nat.le_of_not_lt hb)]
  have he (i j : ℕ) (hj : j ≤ n) : position n k (i,j) = y ↔
      y + k*sigma n j = k*(sigma n i + sigma n n) := by
    have := Nat.mul_le_mul_left k ((sigma_strictMono n).monotone hj)
    simp only [position,Nat.mul_add,Nat.mul_sub]
    omega
  simp only [highPairs,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨i,hi,j,hj,hp,hlt,hv,hy⟩
    have hpi := hp.trans hlt.le
    exact ⟨(i,j),⟨⟨⟨hpi,hi⟩,⟨hp,hj⟩⟩,hlt⟩,(on_iff hpi).mp hv,(he i j hj).mpr hy⟩
  · rintro ⟨⟨i,j⟩,⟨⟨⟨hpi,hi⟩,⟨hp,hj⟩⟩,hlt⟩,hv,hy⟩
    exact ⟨i,hi,j,hj,hp,hlt,(on_iff hpi).mpr hv,(he i j hj).mp hy⟩

theorem aSquarePos_iff (w : Word) (y : ℕ) :
    aSquarePos w (spacing w.length) y ↔ ((A w)^2).testBit y = true := by
  rw [A,a_sq_testBit (show 2 ≤ spacing w.length from le_max_left _ _) (vote_bound w)]
  simp only [aSquarePos,squarePairs,mem_filter,mem_product,mem_Icc,squarePosition]
  constructor
  · rintro ⟨i,hi,j,hj,hp,hij,hvi,hvj,he⟩
    have hpj := hp.trans hij
    exact ⟨(i,j),⟨⟨⟨hp,hi⟩,⟨hpj,hj⟩⟩,hij⟩,⟨(on_iff hp).mp hvi,(on_iff hpj).mp hvj⟩,he⟩
  · rintro ⟨⟨i,j⟩,⟨⟨⟨hp,hi⟩,⟨hpj,hj⟩⟩,hij⟩,⟨hvi,hvj⟩,he⟩
    exact ⟨i,hi,j,hj,hp,hij,(on_iff hp).mpr hvi,(on_iff hpj).mpr hvj,he⟩

theorem eSquarePos_iff (n y : ℕ) :
    eSquarePos n (spacing n) y ↔ ((E n)^2).testBit y = true := by
  rw [E,e_sq_testBit n (show 2 ≤ spacing n from le_max_left _ _)]
  have he (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
      squarePosition (spacing n) (reflectedSigma n) (i,j) = y ↔
       y + spacing n*(sigma n i + sigma n j) =
        spacing n*(sigma n n + sigma n n) + (if i=j then 0 else 1) := by
    have h₁ := (sigma_strictMono n).monotone hi
    have h₂ := (sigma_strictMono n).monotone hj
    have h : reflectedSigma n i + reflectedSigma n j + (sigma n i + sigma n j) =
        sigma n n + sigma n n := by unfold reflectedSigma; omega
    have h' := congrArg (spacing n * ·) h
    dsimp only at h'
    rw [Nat.mul_add] at h'
    simp only [squarePosition]
    omega
  simp only [eSquarePos,squarePairs,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨i,hi,j,hj,hp,hij,h⟩
    exact ⟨(i,j),⟨⟨⟨hp,hi⟩,⟨hp.trans hij,hj⟩⟩,hij⟩,(he i j hi hj).mpr h⟩
  · rintro ⟨⟨i,j⟩,⟨⟨⟨hp,hi⟩,⟨_,hj⟩⟩,hij⟩,h⟩
    exact ⟨i,hi,j,hj,hp,hij,(he i j hi hj).mp h⟩

/-- Concatenate two magnitude blocks when the lower block fits in m bits. -/
def joinPos (m y : ℕ) (low high : ℕ → Prop) : Prop :=
  (y < m ∧ low y) ∨ ∃ i ≤ y, y = m+i ∧ high i

private theorem join_iff {a b m : ℕ} {lo hi : ℕ → Prop} (hb : b < 2^m)
    (hl : ∀ y, lo y ↔ b.testBit y = true) (hh : ∀ y, hi y ↔ a.testBit y = true) (y : ℕ) :
    joinPos m y lo hi ↔ (2^m*a+b).testBit y = true := by
  rw [Nat.testBit_two_pow_mul_add _ hb,joinPos]
  split
  · rename_i h
    rw [and_iff_right h,or_iff_left _,hl]
    rintro ⟨i,_,he,_⟩
    omega
  · rename_i h
    rw [or_iff_right (fun he => h he.1),← hh]
    constructor
    · rintro ⟨i,_,he,hp⟩
      rwa [he,Nat.add_sub_cancel_left]
    · exact fun he => ⟨_,Nat.sub_le _ _,by omega,he⟩

def uPos (w : Word) (k m y : ℕ) : Prop :=
  0 < w.length ∧ joinPos m y (Position.ePos w.length k) (aPos w k)

def vPos (w : Word) (k m t y : ℕ) : Prop :=
  (w.length = 0 ∧ y = 0) ∨ (0 < w.length ∧
    joinPos (2*m) y (fun i => joinPos (m+1) i (eSquarePos w.length k) (bPos w k t))
      (aSquarePos w k))

theorem uPos_iff (w : Word) (y : ℕ) :
    uPos w (spacing w.length) (shift w.length) y ↔ (U w).testBit y = true := by
  by_cases hn : w.length = 0
  · simp [hn,uPos,U]
  have hp := Nat.pos_of_ne_zero hn
  rw [uPos,and_iff_right hp,U,if_neg hn]
  exact join_iff (disjoint w hp).2.1 (ePos_iff _) (aPos_iff w) y

theorem vPos_iff (w : Word) (y : ℕ) :
    vPos w (spacing w.length) (shift w.length) (threshold w.length-1) y ↔
      (V w).testBit y = true := by
  by_cases hn : w.length = 0
  · have h : (1 : ℕ).testBit y = true ↔ y = 0 := by
      rw [← pow_zero 2,Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]
    simp [hn,vPos,V,h]
  have hp := Nat.pos_of_ne_zero hn
  obtain ⟨_,_,he,hb⟩ := disjoint w hp
  rw [vPos,or_iff_right (fun h => hn h.1),and_iff_right hp,V,if_neg hn]
  exact join_iff hb (join_iff he (eSquarePos_iff _) (bPos_iff w hp)) (aSquarePos_iff w) y

end PlanarHgas.FixedField.Shifted
