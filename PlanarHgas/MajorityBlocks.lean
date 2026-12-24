import PlanarHgas.MajorityWires

/-! Equal-width blocks in the projection of Theorem 5.4. Each block
contains a sign bit and exactly 2^(4k+3) magnitude bits. -/

namespace PlanarHgas.FixedField
open BitWords Counting

def pad (n : ℕ) : ℕ := 2 ^ (4 * k n + 3)

theorem pad_pos (n : ℕ) : 0 < pad n := by unfold pad; positivity

private theorem pad_eq (n : ℕ) : pad n = (2 ^ k n)^4 * 8 := by
  rw [pad,pow_add,Nat.mul_comm 4,pow_mul, show (2 : ℕ)^3 = 8 by decide]

theorem pad_le (n : ℕ) : pad n ≤ 128 * (n+1)^4 := by
  have he : 2 ^ k n ≤ 2 * (n+1) := by
    by_cases hn : n = 0
    · subst n; decide
    rw [k,pow_succ]
    have := Nat.log2_self_le hn
    omega
  rw [pad_eq]
  exact (Nat.mul_le_mul_right 8 (Nat.pow_le_pow_left he 4)).trans_eq (by ring)

theorem pad_ge {n : ℕ} (hn : 0 < n) : 2*k n*sigma n n < pad n := by
  have hk : k n ≤ n := (Nat.log2_lt hn.ne').mpr Nat.lt_two_pow_self
  have hl : sigma n n ≤ 4 * n^3 := by
    have h1 := Nat.pow_le_pow_right hn (show 1 ≤ 3 by decide)
    have h2 := Nat.pow_le_pow_right hn (show 2 ≤ 3 by decide)
    rw [pow_one] at h1
    rw [show sigma n n = 2*n^3 + n^2 + n by unfold sigma W; ring]
    omega
  rw [pad_eq]
  calc
    _ ≤ 2*n*(4*n^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hl
    _ = n^4*8 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (show n < 2 ^ k n from Nat.lt_log2_self) (by decide)) (by decide)

inductive Label
  | zero
  | one
  | minusA
  | plusB
  | minusE
  deriving DecidableEq, Repr

def Label.block (w : Word) : Label → Block
  | .zero => (false,0)
  | .one => (false,1)
  | .minusA => (true, Counting.a w.length (k w.length) (vote w))
  | .plusB => (false, Counting.b w.length (k w.length) (threshold w.length) (vote w))
  | .minusE => (true, Counting.e w.length (k w.length))

def Label.value (w : Word) (l : Label) : ℚ :=
  signed (l.block w).1 (l.block w).2

def Label.wire (n : ℕ) (l : Label) : ℕ → Wire n
  | 0 => .fixed (decide (l = .minusA ∨ l = .minusE))
  | r+1 => match l with
    | .zero => .fixed false
    | .one => .fixed (decide (r = 0))
    | .minusA => wireA n r
    | .plusB => wireB n r
    | .minusE => wireE n r

private theorem label_fit (w : Word) (l : Label) (hn : 0 < w.length) :
    (l.block w).2 < 2 ^ pad w.length := by
  have hp := pad_ge hn
  have hk : 0 < k w.length := Nat.succ_pos _
  have ha := a_lt hk (vote_bound w)
  have he := e_lt w.length hk
  have ht : 0 < threshold w.length := by unfold threshold; omega
  have ht' : threshold w.length ≤ w.length := by unfold threshold; omega
  have hb := b_lt ht ht' (show w.length < 2 ^ k w.length from Nat.lt_log2_self) (vote_bound w)
  have hL := sigma_strictMono w.length hn
  have hm : k w.length * (sigma w.length w.length + 1) ≤
      2*k w.length*sigma w.length w.length := by
    rw [Nat.mul_assoc,Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have hm' := Nat.mul_le_mul_left (k w.length) (Nat.le_succ (sigma w.length w.length))
  cases l with
  | zero => exact Nat.two_pow_pos _
  | one => exact Nat.one_lt_two_pow (pad_pos _).ne'
  | minusA => exact ha.trans_le (Nat.pow_le_pow_right (by decide) (hm.trans hp.le))
  | plusB => exact hb.trans_le (Nat.pow_le_pow_right (by decide) hp.le)
  | minusE => exact he.trans_le (Nat.pow_le_pow_right (by decide) (hm'.trans (hm.trans hp.le)))

private theorem one_bit (r : ℕ) : (1 : ℕ).testBit r = decide (r = 0) := by
  simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := r))

private theorem label_digit (w : Word) (l : Label) (hn : 0 < w.length) (r : ℕ) :
    (l.wire w.length r).eval w = digit (l.block w) r := by
  cases r with
  | zero => cases l <;> rfl
  | succ r =>
    cases l with
    | zero => exact (Nat.zero_testBit _).symm
    | one => exact (one_bit _).symm
    | minusA => exact wireA_spec w r
    | plusB => exact wireB_spec w hn r
    | minusE => exact wireE_spec w r

/-- For the empty input the two components are x^d and y^d. -/
def label (d n : ℕ) (row : Bool) (i : ℕ) (den : Bool) : Label :=
  if den then .one
  else if n = 0 then
    if i = (if row then d else 0) then .one else .zero
  else if i = 0 ∨ i = d-1 then
    if row then .one else .minusA
  else if i = 1 ∨ i = d then
    if row then .minusE else .plusB
  else .zero

def slotLabel (d n j : ℕ) : Label :=
  let row := decide (d+1 ≤ j/2)
  label d n row (j/2 - if row then d+1 else 0) (decide (j%2 = 1))

theorem slotLabel_eq (d n : ℕ) (row : Bool) (i : Fin (d+1)) (den : Bool) :
    slotLabel d n (slot d row i.val den) = label d n row i.val den := by
  have hr : decide (d+1 ≤ slot d row i.val den / 2) = row := by
    cases row <;> cases den <;> simp [slot] <;> omega
  have hi : slot d row i.val den / 2 - (if row then d+1 else 0) = i.val := by
    cases row <;> cases den <;> simp [slot] <;> omega
  have hd : decide (slot d row i.val den % 2 = 1) = den := by
    cases den <;> simp [slot]
  unfold slotLabel
  simp only [hr,hi,hd]

/-- The type of a wire rules out input negations and gates combining bits. -/
def wire (d n j : ℕ) : Wire n :=
  (slotLabel d n (j/(pad n+1))).wire n (j%(pad n+1))

def project (d : ℕ) (w : Word) : Word :=
  List.ofFn fun j : Fin (size d (pad w.length)) => (wire d w.length j.val).eval w

theorem project_length (d : ℕ) (w : Word) : (project d w).length = size d (pad w.length) :=
  List.length_ofFn

theorem project_length_le (d : ℕ) (w : Word) :
    (project d w).length ≤ (128 * (w.length+1)^4 + 1) * (4*(d+1)) := by
  rw [project_length,size]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (pad_le _))

theorem project_bit (d : ℕ) (w : Word) (j : ℕ) (hj : j < size d (pad w.length)) :
    bitAt (project d w) j = (wire d w.length j).eval w := by
  simp [bitAt,project,hj]

theorem project_digit (d : ℕ) (w : Word) (row : Bool) (i : Fin (d+1)) (den : Bool)
    (r : ℕ) (hr : r ≤ pad w.length) :
    bitAt (project d w) ((pad w.length+1)*slot d row i.val den + r) =
      digit ((label d w.length row i.val den).block w) r := by
  have hj : (pad w.length+1)*slot d row i.val den + r < size d (pad w.length) := by
    have he := Nat.mul_le_mul_left (pad w.length+1) (slot_lt row den i)
    rw [Nat.mul_succ] at he
    unfold size
    omega
  rw [project_bit _ _ _ hj, wire, Nat.mul_add_div (Nat.succ_pos _),
    Nat.div_eq_of_lt (Nat.lt_succ_of_le hr), Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hr), slotLabel_eq]
  by_cases hn : w.length = 0
  · have h : label d w.length row i.val den = .one ∨ label d w.length row i.val den = .zero := by
      simp only [label,hn,if_true]
      split_ifs <;> simp
    rcases h with h | h <;> rw [h] <;> cases r with
    | zero => rfl
    | succ r => first | exact (one_bit r).symm | exact (Nat.zero_testBit r).symm
  · exact label_digit w _ (Nat.pos_of_ne_zero hn) r

def projectedCoeffs (d : ℕ) (w : Word) (row : Bool) : Coeff d := fun i =>
  (label d w.length row i.val false).value w

theorem read_project {d : ℕ} (hd : 0 < d) (w : Word) :
    read d (project d w) = some (projectedCoeffs d w false, projectedCoeffs d w true) := by
  apply read_of_digits hd (pad_pos _) (project_length d w)
    (fun row i den => (label d w.length row i.val den).block w)
  · intro row i den
    by_cases hn : w.length = 0
    · simp only [label,hn,if_true]
      split_ifs <;> first | exact Nat.two_pow_pos _ | exact Nat.one_lt_two_pow (pad_pos _).ne'
    · exact label_fit w _ (Nat.pos_of_ne_zero hn)
  · intro row i; simp [label,Label.block]
  · exact project_digit d w

end PlanarHgas.FixedField
