import PlanarHgas.MajorityProjection

/-! Arithmetic predicates for the output length and wire positions.
After expanding the definitions, the natural-number quantifiers are
bounded by polynomials and the atoms use order, addition, multiplication
and BIT. Fixed powers are repeated products. The two Boolean indices
abbreviate four cases. These are formulas over natural indices as in
Section 5. The simulation of index arithmetic on finite tuples and the
translation to uniform circuits are separate issues. -/

namespace PlanarHgas.FixedField.Position
open Counting

/-- The highest set bit, with index zero for the empty input. -/
def highest (n h : ℕ) : Prop :=
  (n = 0 ∧ h = 0) ∨
  (n.testBit h = true ∧ ∀ i ≤ n, h < i → ¬n.testBit i = true)

/-- The magnitude width has one nonzero bit. -/
def padding (h m : ℕ) : Prop :=
  m.testBit (4*(h+1)+3) = true ∧
  ∀ i ≤ m, m.testBit i = true → i = 4*(h+1)+3

/-- The integer written into the middle block of b. -/
def middle (n t : ℕ) : Prop :=
  (n = 0 ∧ t = 0) ∨ (2*t < n ∧ n ≤ 2*t+2)

def parameters (n h m t : ℕ) : Prop :=
  highest n h ∧ padding h m ∧ middle n t

def lengthRule (d n L : ℕ) : Prop :=
  ∃ h ≤ n, ∃ m ≤ 128*(n+1)^4, highest n h ∧ padding h m ∧ L = (m+1)*(4*(d+1))

private theorem bit_index {n i : ℕ} (h : n.testBit i = true) : i ≤ n.log2 := by
  by_contra! hlt
  have he := Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hlt))
  simp [h] at he

theorem highest_iff {n h : ℕ} : highest n h ↔ h = n.log2 := by
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨hb,ht⟩)
    · rfl
    · have hn : n ≠ 0 := by rintro rfl; simp at hb
      exact le_antisymm (bit_index hb) (le_of_not_gt fun he =>
        ht _ (Nat.log2_le_self n) he (Nat.testBit_log2 hn))
  · rintro rfl
    by_cases hn : n = 0
    · exact Or.inl ⟨hn,by subst n; rfl⟩
    · exact Or.inr ⟨Nat.testBit_log2 hn,fun _ _ hlt he => hlt.not_ge (bit_index he)⟩

theorem padding_iff {h m : ℕ} : padding h m ↔ m = 2^(4*(h+1)+3) := by
  constructor
  · rintro ⟨hb,hu⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow,Bool.eq_iff_iff,decide_eq_true_eq]
    exact ⟨fun he => (hu _ ((bit_index he).trans (Nat.log2_le_self _)) he).symm,
      fun he => he ▸ hb⟩
  · rintro rfl
    simp only [padding, Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨trivial, fun _ _ he => he.symm⟩

theorem middle_iff {n t : ℕ} : middle n t ↔ t = threshold n - 1 := by
  unfold middle threshold
  omega

theorem lengthRule_iff {d n L : ℕ} : lengthRule d n L ↔ L = size d (pad n) := by
  constructor
  · rintro ⟨h,_,m,_,hh,hm,he⟩
    rw [highest_iff] at hh
    subst h
    rw [padding_iff] at hm
    subst m
    exact he
  · intro he
    exact ⟨_,Nat.log2_le_self n,_,pad_le n,highest_iff.mpr rfl,padding_iff.mpr rfl,he⟩

/-- Bit positions of the constant e, expressed without truncated subtraction. -/
def ePos (n k y : ℕ) : Prop :=
  ∃ j ≤ n, 1 ≤ j ∧ y + k*sigma n j = k*sigma n n

/-- Source i is zero-based. The second index j in the Sidon difference
is one-based. -/
def highPos (n k y i : ℕ) : Prop :=
  ∃ j ≤ n, 1 ≤ j ∧ j < i+1 ∧ y + k*sigma n j = k*(sigma n (i+1) + sigma n n)

def midPos (n k t y : ℕ) : Prop :=
  ∃ u ≤ y, y = k*sigma n n + u ∧ t.testBit u = true

/-- The constant-one test for a magnitude bit. -/
def oneMag (n k t y : ℕ) : Label → Prop
  | .zero => False
  | .one => y = 0
  | .minusA => False
  | .minusE => ePos n k y
  | .plusB => y < k*sigma n n ∨
      (k*sigma n n ≤ y ∧ y < k*(sigma n n+1) ∧ midPos n k t y)

/-- The unchanged-input test for a magnitude bit. -/
def sourceMag (n k i y : ℕ) : Label → Prop
  | .minusA => k*sigma n (i+1) = y
  | .plusB => k*(sigma n n+1) ≤ y ∧ highPos n k y i
  | _ => False

private theorem ePos_iff {n u y : ℕ} :
    ePos n u y ↔ ∃ j ∈ Finset.Icc 1 n, u*(sigma n n - sigma n j) = y := by
  have h (j : ℕ) (hj : j ≤ n) :
      u*(sigma n n - sigma n j) = y ↔ y + u*sigma n j = u*sigma n n := by
    have he := Nat.mul_le_mul_left u ((sigma_strictMono n).monotone hj)
    rw [Nat.mul_sub]
    omega
  constructor
  · rintro ⟨j,hj,hp,he⟩
    exact ⟨j,Finset.mem_Icc.mpr ⟨hp,hj⟩,(h j hj).mpr he⟩
  · rintro ⟨j,hj,he⟩
    obtain ⟨hp,hl⟩ := Finset.mem_Icc.mp hj
    exact ⟨j,hl,hp,(h j hl).mp he⟩

private theorem highPos_iff {n y i : ℕ} :
    highPos n (k n) y i ↔ highAt n y (i+1) = true := by
  have h (j : ℕ) (hj : j ≤ n) :
      position n (k n) (i+1,j) = y ↔
        y + k n * sigma n j = k n * (sigma n (i+1) + sigma n n) := by
    have he := Nat.mul_le_mul_left (k n) ((sigma_strictMono n).monotone hj)
    simp only [position,Nat.mul_add,Nat.mul_sub]
    omega
  simp only [highAt,anyIndex_spec,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,hp,hi,he⟩
    exact ⟨j,Finset.mem_Icc.mpr ⟨hp,hj⟩,hi,(h j hj).mpr he⟩
  · rintro ⟨j,hj,hi,he⟩
    obtain ⟨hp,hl⟩ := Finset.mem_Icc.mp hj
    exact ⟨j,hl,hp,hi,(h j hl).mp he⟩

private theorem midPos_iff {n u t y : ℕ} (h : u*sigma n n ≤ y) :
    midPos n u t y ↔ t.testBit (y-u*sigma n n) = true := by
  constructor
  · rintro ⟨s,_,he,hb⟩
    rwa [he,Nat.add_sub_cancel_left]
  · intro hb
    exact ⟨_,Nat.sub_le _ _,by omega,hb⟩

private theorem pick_not_true (n : ℕ) (p : ℕ → Bool) : pick n p ≠ .fixed true := by
  unfold pick
  split <;> simp

theorem oneMag_iff (n y : ℕ) (l : Label) :
    oneMag n (k n) (threshold n - 1) y l ↔ l.wire n (y+1) = .fixed true := by
  cases l with
  | zero => simp [oneMag,Label.wire]
  | one => simp [oneMag,Label.wire]
  | minusA => exact iff_of_false id (pick_not_true _ _)
  | minusE => simp [oneMag,Label.wire,wireE,ePos_iff,anyIndex_spec]
  | plusB =>
    rw [oneMag,Label.wire,wireB]
    by_cases h : y < k n * sigma n n
    · simp [h]
    rw [if_neg h,or_iff_right h,and_iff_right (Nat.le_of_not_lt h)]
    by_cases h' : y < k n * (sigma n n+1)
    · simp [h',midPos_iff (Nat.le_of_not_lt h)]
    · simp [h',pick_not_true]

theorem sourceMag_iff {n : ℕ} (i : Fin n) (y : ℕ) (l : Label) :
    sourceMag n (k n) i.val y l ↔ l.wire n (y+1) = .source i := by
  cases l with
  | zero => simp [sourceMag,Label.wire]
  | one => simp [sourceMag,Label.wire]
  | minusE => simp [sourceMag,Label.wire,wireE]
  | minusA => simp [sourceMag,Label.wire,wireA,pick_source (aAt_unique _ _),aAt]
  | plusB =>
    have he := Nat.mul_le_mul_left (k n) (Nat.le_succ (sigma n n))
    rw [sourceMag,Label.wire,wireB,highPos_iff]
    split
    · rename_i h
      simp [(h.trans_le he).not_ge]
    split
    · rename_i h
      simp [h.not_ge]
    · rename_i h
      simp [Nat.le_of_not_lt h,pick_source (highAt_unique _ _)]

/-- The finite cases for a block label use only equality tests. -/
def labelRule (d n : ℕ) (row : Bool) (i : ℕ) (den : Bool) : Label :=
  if den then .one
  else if n = 0 then
    if i = (if row then d else 0) then .one else .zero
  else if i = 0 ∨ i+1 = d then
    if row then .one else .minusA
  else if i = 1 ∨ i = d then
    if row then .minusE else .plusB
  else .zero

private theorem labelRule_eq (d n : ℕ) (row : Bool) (i : ℕ) (den : Bool) :
    labelRule d n row i den = label d n row i den := by
  have h : (i = 0 ∨ i+1 = d) ↔ (i = 0 ∨ i = d-1) := by omega
  simp only [labelRule,label,h]

/-- The two queries are constant one (none) and copy source i (some i).
The sign bit has offset zero. -/
def matchesBit (n k t r : ℕ) (l : Label) : Option ℕ → Prop
  | none => (r = 0 ∧ (l = .minusA ∨ l = .minusE)) ∨
      ∃ y ≤ r, r = y+1 ∧ oneMag n k t y l
  | some i => ∃ y ≤ r, r = y+1 ∧ sourceMag n k i y l

def mark (d n j : ℕ) (s : Option ℕ) : Prop :=
  ∃ h ≤ n, ∃ m ≤ 128*(n+1)^4, ∃ t ≤ n, parameters n h m t ∧
    ∃ i ≤ d, ∃ r ≤ m, ∃ row den : Bool,
      j = (m+1)*slot d row i den + r ∧
      matchesBit n (h+1) t r (labelRule d n row i den) s

def target {n : ℕ} : Option (Fin n) → Wire n
  | none => .fixed true
  | some i => .source i

private theorem shifted (r : ℕ) (p : ℕ → Prop) :
    (∃ y ≤ r+1, r+1 = y+1 ∧ p y) ↔ p r := by
  constructor
  · rintro ⟨y,_,h,hp⟩
    exact Nat.succ.inj h ▸ hp
  · exact fun h => ⟨_,Nat.le_succ _,rfl,h⟩

private theorem matchesBit_iff {n : ℕ} (r : ℕ) (l : Label) (s : Option (Fin n)) :
    matchesBit n (k n) (threshold n - 1) r l (s.map Fin.val) ↔
      l.wire n r = target s := by
  cases s with
  | none =>
    cases r with
    | zero => simp [matchesBit,Label.wire,target]
    | succ r => simp only [Option.map_none,matchesBit,Nat.succ_ne_zero,false_and,false_or,
        shifted,oneMag_iff,target]
  | some i =>
    cases r with
    | zero => simp [matchesBit,Label.wire,target]
    | succ r => simp only [Option.map_some,matchesBit,shifted,sourceMag_iff,target]

private theorem address {d n j : ℕ} (hj : j < size d (pad n)) :
    ∃ (row den : Bool) (i : Fin (d+1)) (r : ℕ), r ≤ pad n ∧
      j = (pad n+1)*slot d row i.val den + r := by
  let u := j / (pad n + 1)
  have hu : u < 4*(d+1) := by
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by rw [Nat.mul_comm]; exact hj)
  have he : ∃ (row den : Bool) (i : Fin (d+1)), slot d row i.val den = u := by
    by_cases h : u/2 < d+1
    · refine ⟨false,decide (u%2=1),⟨u/2,h⟩,?_⟩
      by_cases hh : u%2=1 <;> simp [slot,hh] <;> omega
    · refine ⟨true,decide (u%2=1),⟨u/2-(d+1),by omega⟩,?_⟩
      by_cases hh : u%2=1 <;> simp [slot,hh] <;> omega
  obtain ⟨row,den,i,hi⟩ := he
  refine ⟨row,den,i,j%(pad n+1),Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)),?_⟩
  rw [hi,add_comm]
  exact (Nat.mod_add_div _ _).symm

theorem wire_address (d n : ℕ) (row den : Bool) (i : Fin (d+1)) (r : ℕ) (hr : r ≤ pad n) :
    wire d n ((pad n+1)*slot d row i.val den + r) =
      (label d n row i.val den).wire n r := by
  rw [wire,Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt (Nat.lt_succ_of_le hr),
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hr),slotLabel_eq]

theorem mark_iff {n : ℕ} (d j : ℕ) (s : Option (Fin n)) :
    mark d n j (s.map Fin.val) ↔ j < size d (pad n) ∧ wire d n j = target s := by
  constructor
  · rintro ⟨h,_,m,_,t,_,⟨hh,hm,ht⟩,i,hi,r,hr,row,den,rfl,he⟩
    rw [highest_iff] at hh
    subst h
    have hm' : m = pad n := padding_iff.mp hm
    subst m
    rw [middle_iff] at ht
    subst t
    let u : Fin (d+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    constructor
    · have h := Nat.mul_le_mul_left (pad n+1) (slot_lt row den u)
      rw [Nat.mul_succ] at h
      change (pad n+1)*slot d row u.val den + r < (pad n+1)*(4*(d+1))
      omega
    · rw [labelRule_eq] at he
      exact (wire_address d n row den u r hr).trans ((matchesBit_iff _ _ _).mp he)
  · rintro ⟨hj,hw⟩
    obtain ⟨row,den,i,r,hr,rfl⟩ := address hj
    refine ⟨_,Nat.log2_le_self n,_,pad_le n,threshold n - 1,by unfold threshold; omega,
      ⟨highest_iff.mpr rfl,padding_iff.mpr rfl,middle_iff.mpr rfl⟩,
      i.val,Nat.le_of_lt_succ i.isLt,r,hr,row,den,rfl,?_⟩
    rw [labelRule_eq]
    exact (matchesBit_iff _ _ _).mpr ((wire_address d n row den i r hr).symm.trans hw)

theorem one_iff (d n j : ℕ) :
    mark d n j none ↔ j < size d (pad n) ∧ wire d n j = .fixed true :=
  mark_iff d j (n := n) none

theorem source_iff (d n j : ℕ) (i : Fin n) :
    mark d n j (some i.val) ↔ j < size d (pad n) ∧ wire d n j = .source i :=
  mark_iff d j (some i)

theorem zero_iff {d n j : ℕ} (hj : j < size d (pad n)) :
    (¬mark d n j none ∧ ∀ i < n, ¬mark d n j (some i)) ↔ wire d n j = .fixed false := by
  constructor
  · rintro ⟨h,h'⟩
    cases he : wire d n j with
    | fixed b =>
      cases b with
      | false => rfl
      | true => exact (h ((one_iff _ _ _).mpr ⟨hj,he⟩)).elim
    | source i => exact (h' i.val i.isLt ((source_iff _ _ _ i).mpr ⟨hj,he⟩)).elim
  · intro he
    refine ⟨fun h => ?_,fun i hi h => ?_⟩
    · have hh := (one_iff _ _ _).mp h
      simp [he] at hh
    · have hh := (source_iff d n j ⟨i,hi⟩).mp h
      simp [he] at hh

theorem output_length (d : ℕ) (w : BitWords.Word) (L : ℕ) :
    lengthRule d w.length L ↔ L = (project d w).length := by
  rw [lengthRule_iff,project_length]

/-- One constant test and an OR of the selected input bits, valid also
outside the output range where all tests are false. -/
theorem output_bit (d : ℕ) (w : BitWords.Word) (j : ℕ) :
    bitAt (project d w) j = true ↔
      mark d w.length j none ∨ ∃ i < w.length, mark d w.length j (some i) ∧ bitAt w i = true := by
  constructor
  · intro h
    have hj : j < size d (pad w.length) := by
      by_contra! he
      rw [← project_length] at he
      simp [bitAt,List.getElem?_eq_none he] at h
    rw [project_bit d w j hj] at h
    cases hw : wire d w.length j with
    | fixed b =>
      rw [hw,Wire.eval] at h
      subst b
      exact Or.inl ((one_iff _ _ _).mpr ⟨hj,hw⟩)
    | source i =>
      rw [hw,Wire.eval] at h
      exact Or.inr ⟨i.val,i.isLt,(source_iff _ _ _ i).mpr ⟨hj,hw⟩,h⟩
  · rintro (h | ⟨i,hi,h,hb⟩)
    · obtain ⟨hj,hw⟩ := (one_iff _ _ _).mp h
      rw [project_bit d w j hj, hw]
      rfl
    · obtain ⟨hj,hw⟩ := (source_iff d w.length j ⟨i,hi⟩).mp h
      rw [project_bit d w j hj, hw]
      exact hb

end PlanarHgas.FixedField.Position
