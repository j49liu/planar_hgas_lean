import PlanarHgas.MajorityPosition

/-! The sign-magnitude blocks of Theorem 9.3 and Corollary 9.5. The
empty input uses u = 0 and v = 1, hence has positive determinant. -/

namespace PlanarHgas.FixedField.Shifted
open BitWords Counting

def shift (n : ℕ) := 2 * spacing n * sigma n n + 2

def bits (n : ℕ) := if n = 0 then 1 else 2 ^ (4 * spacing n + 6)

def A (w : Word) := Counting.a w.length (spacing w.length) (vote w)
def B (w : Word) := Counting.b w.length (spacing w.length) (threshold w.length) (vote w)
def E (n : ℕ) := Counting.e n (spacing n)

def U (w : Word) :=
  if w.length = 0 then 0 else 2 ^ shift w.length * A w + E w.length

def V (w : Word) :=
  if w.length = 0 then 1 else
    2 ^ (2*shift w.length) * (A w)^2 +
      (2 ^ (shift w.length+1) * B w + (E w.length)^2)

theorem U_eq (w : Word) (hn : 0 < w.length) :
    (U w : ℤ) = shiftedU (shift w.length) (A w) (E w.length) := by
  simp [U,hn.ne',shiftedU]

theorem V_eq (w : Word) (hn : 0 < w.length) :
    (V w : ℤ) = shiftedV (shift w.length) (A w) (B w) (E w.length) := by
  simp [V,hn.ne',shiftedV,add_assoc]

theorem bits_pos (n : ℕ) : 0 < bits n := by unfold bits; split <;> positivity

private theorem bits_eq {n : ℕ} (hn : 0 < n) : bits n = (2 ^ spacing n)^4 * 64 := by
  rw [bits, if_neg hn.ne', pow_add, Nat.mul_comm 4, pow_mul, show (2 : ℕ)^6 = 64 by decide]

theorem bits_le (n : ℕ) : bits n ≤ 16384 * (n+1)^4 := by
  by_cases hn : n = 0
  · subst n; decide
  have he : 2 ^ spacing n ≤ 4 * (n+1) := by
    unfold spacing
    rcases le_total (n.log2 + 1) 2 with h | h
    · rw [max_eq_left h]; norm_num
    · rw [max_eq_right h,pow_succ]
      have := Nat.log2_self_le hn
      omega
  rw [bits_eq (Nat.pos_of_ne_zero hn)]
  exact (Nat.mul_le_mul_right 64 (Nat.pow_le_pow_left he 4)).trans_eq (by ring)

theorem shift_le_bits {n : ℕ} (hn : 0 < n) : 4 * shift n ≤ bits n := by
  let t := 2 ^ spacing n
  have ht : 0 < t := Nat.two_pow_pos _
  have hk : spacing n ≤ t := Nat.lt_two_pow_self.le
  have hnt : n ≤ t := (spacing_bound n).le
  have hl : sigma n n ≤ 4*t^3 := by
    have h₁ := hnt.trans (Nat.le_pow (by decide : 0 < 3))
    have h₂ := (Nat.pow_le_pow_left hnt 2).trans
      (Nat.pow_le_pow_right ht (by decide : 2 ≤ 3))
    have h₃ := Nat.pow_le_pow_left hnt 3
    rw [show sigma n n = 2*n^3 + n^2 + n by unfold sigma W; ring]
    omega
  have he : 2*spacing n*sigma n n ≤ 8*t^4 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) hl).trans_eq (by ring)
  rw [bits_eq hn,shift]
  change _ ≤ t^4 * 64
  have := Nat.pow_pos (n := 4) ht
  omega

theorem disjoint (w : Word) (hn : 0 < w.length) :
    let m := shift w.length
    A w < 2^m ∧ E w.length < 2^m ∧ (E w.length)^2 < 2^(m+1) ∧
      2^(m+1)*B w + (E w.length)^2 < 2^(2*m) :=
  shifted_blocks (t := threshold w.length) (by unfold threshold; omega)
    (by unfold threshold; omega) (spacing_bound _) (vote_bound w)

private theorem join_lt {a b m : ℕ} (ha : a < 2^m) (hb : b < 2^m) :
    2^m*a + b < 2^(2*m) := by
  have h := Nat.mul_le_mul_left (2^m) ha
  rw [Nat.mul_succ] at h
  rw [two_mul,pow_add]
  omega

theorem U_lt (w : Word) : U w < 2 ^ bits w.length := by
  by_cases hn : w.length = 0
  · simp [U,hn,bits]
  have h := shift_le_bits (Nat.pos_of_ne_zero hn)
  obtain ⟨ha,he,_⟩ := disjoint w (Nat.pos_of_ne_zero hn)
  rw [U,if_neg hn]
  exact (join_lt ha he).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem V_lt (w : Word) : V w < 2 ^ bits w.length := by
  by_cases hn : w.length = 0
  · simp [V,hn,bits]
  obtain ⟨ha,_,_,hb⟩ := disjoint w (Nat.pos_of_ne_zero hn)
  have ha' : (A w)^2 < 2^(2 * shift w.length) := by
    rw [Nat.mul_comm 2,pow_mul]
    exact Nat.pow_lt_pow_left ha (by decide)
  rw [V,if_neg hn]
  refine (join_lt ha' hb).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  have := shift_le_bits (Nat.pos_of_ne_zero hn)
  omega

inductive Entry
  | zero
  | one
  | u
  | minusU
  | minusV
  deriving DecidableEq, Repr

def Entry.values (u v : ℕ) : Entry → Block
  | .zero => (false,0)
  | .one => (false,1)
  | .u => (false,u)
  | .minusU => (true,u)
  | .minusV => (true,v)

def Entry.block (w : Word) (e : Entry) : Block := e.values (U w) (V w)

theorem Entry.bound (w : Word) (e : Entry) : (e.block w).2 < 2 ^ bits w.length := by
  cases e with
  | zero => exact Nat.two_pow_pos _
  | one => exact Nat.one_lt_two_pow (bits_pos _).ne'
  | u | minusU => exact U_lt w
  | minusV => exact V_lt w

/-- In centre mode add the two x-leading terms of the positive factor
when the degree exceeds one. The tests overlap harmlessly at degree one. -/
def entry (centre : Bool) (d : ℕ) (row : Bool) (i : ℕ) (den : Bool) : Entry :=
  if den then .one
  else if i + 1 = d ∨ (centre ∧ i = 0) then
    if row then .one else .u
  else if i = d ∨ (centre ∧ i = 1) then
    if row then .minusU else .minusV
  else .zero

def slotEntry (centre : Bool) (d j : ℕ) : Entry :=
  let row := decide (d+1 ≤ j/2)
  entry centre d row (j/2 - if row then d+1 else 0) (decide (j%2 = 1))

theorem slotEntry_eq (centre : Bool) (d : ℕ) (row : Bool) (i : Fin (d+1)) (den : Bool) :
    slotEntry centre d (slot d row i.val den) = entry centre d row i.val den := by
  have hr : decide (d+1 ≤ slot d row i.val den / 2) = row := by
    cases row <;> cases den <;> simp [slot] <;> omega
  have hi : slot d row i.val den / 2 - (if row then d+1 else 0) = i.val := by
    cases row <;> cases den <;> simp [slot] <;> omega
  have hd : decide (slot d row i.val den % 2 = 1) = den := by
    cases den <;> simp [slot]
  unfold slotEntry
  simp only [hr,hi,hd]

def output (centre : Bool) (d : ℕ) (w : Word) : Word :=
  let m := bits w.length
  let u := U w
  let v := V w
  List.ofFn fun j : Fin (size d m) =>
    digit ((slotEntry centre d (j.val/(m+1))).values u v) (j.val%(m+1))

theorem output_length (centre : Bool) (d : ℕ) (w : Word) :
    (output centre d w).length = size d (bits w.length) := List.length_ofFn

theorem output_length_le (centre : Bool) (d : ℕ) (w : Word) :
    (output centre d w).length ≤ (16384*(w.length+1)^4 + 1) * (4*(d+1)) := by
  rw [output_length,size]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (bits_le _))

theorem output_digit (centre : Bool) (d : ℕ) (w : Word) (row : Bool) (i : Fin (d+1)) (den : Bool)
    (r : ℕ) (hr : r ≤ bits w.length) :
    bitAt (output centre d w) ((bits w.length+1)*slot d row i.val den + r) =
      digit ((entry centre d row i.val den).block w) r := by
  have hj : (bits w.length+1)*slot d row i.val den + r < size d (bits w.length) := by
    have he := Nat.mul_le_mul_left (bits w.length+1) (slot_lt row den i)
    rw [Nat.mul_succ] at he
    unfold size
    omega
  unfold output bitAt
  dsimp only
  rw [List.getElem?_ofFn,dif_pos hj]
  dsimp only
  rw [Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (Nat.lt_succ_of_le hr),
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hr),slotEntry_eq]
  rfl

def coeffs (centre : Bool) (d : ℕ) (w : Word) (row : Bool) : Coeff d := fun i =>
  let b := (entry centre d row i.val false).block w
  signed b.1 b.2

theorem read_output (centre : Bool) {d : ℕ} (hd : 0 < d) (w : Word) :
    read d (output centre d w) = some (coeffs centre d w false, coeffs centre d w true) := by
  apply read_of_digits hd (bits_pos _) (output_length centre d w)
    (fun row i den => (entry centre d row i.val den).block w)
  · exact fun _ _ _ => Entry.bound w _
  · intro row i; simp [entry,Entry.block,Entry.values]
  · exact output_digit centre d w

end PlanarHgas.FixedField.Shifted
