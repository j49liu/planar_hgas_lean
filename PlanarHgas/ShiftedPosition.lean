import PlanarHgas.ShiftedDynamics
import PlanarHgas.ShiftedDigits

/-! Output positions in the fixed-degree Lyapunov and centre reductions.
The formulas quantify over polynomially bounded indices. Their only tests
on the input word are individual bits and pairs of bits. -/

namespace PlanarHgas.FixedField.Shifted
open BitWords

def spacingRule (h k : ℕ) : Prop :=
  (h+1 ≤ 2 ∧ k = 2) ∨ (2 ≤ h+1 ∧ k = h+1)

def widthRule (n k m : ℕ) : Prop :=
  (n = 0 ∧ m = 1) ∨ (0 < n ∧ m.testBit (4*k+6) = true ∧
    ∀ i ≤ m, m.testBit i = true → i = 4*k+6)

def layout (n h k m t : ℕ) : Prop :=
  Position.highest n h ∧ spacingRule h k ∧ widthRule n k m ∧ Position.middle n t

def lengthRule (d n L : ℕ) : Prop :=
  ∃ h ≤ n, ∃ k ≤ n+2, ∃ m ≤ 16384*(n+1)^4, ∃ t ≤ n,
    layout n h k m t ∧ L = (m+1)*(4*(d+1))

private theorem widthRule_iff (n m : ℕ) : widthRule n (spacing n) m ↔ m = bits n := by
  by_cases hn : n = 0
  · simp [widthRule,hn,bits]
  simp only [widthRule,hn,false_and,false_or,and_iff_right (Nat.pos_of_ne_zero hn),bits,
    if_false]
  constructor
  · rintro ⟨hb,hu⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow,Bool.eq_iff_iff,decide_eq_true_eq]
    refine ⟨fun hi => (hu _ ?_ hi).symm, fun he => he ▸ hb⟩
    by_contra! hm
    have h := Nat.testBit_lt_two_pow (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hm.le))
    simp [hi] at h
  · rintro rfl
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]
    exact ⟨trivial, fun _ _ he => he.symm⟩

theorem layout_iff {n h k m t : ℕ} :
    layout n h k m t ↔
      h = n.log2 ∧ k = spacing n ∧ m = bits n ∧ t = threshold n-1 := by
  rw [layout,Position.highest_iff,Position.middle_iff]
  apply and_congr_right
  rintro rfl
  rw [show spacingRule n.log2 k ↔ k = spacing n by unfold spacingRule spacing; omega]
  apply and_congr_right
  rintro rfl
  rw [widthRule_iff]

private theorem spacing_le (n : ℕ) : spacing n ≤ n+2 := by
  have := Nat.log2_le_self n
  unfold spacing
  omega

private theorem threshold_le (n : ℕ) : threshold n - 1 ≤ n := by
  unfold threshold
  omega

theorem lengthRule_iff (mode : Bool) (d : ℕ) (w : Word) (L : ℕ) :
    lengthRule d w.length L ↔ L = (output mode d w).length := by
  rw [output_length]
  constructor
  · rintro ⟨h,_,k,_,m,_,t,_,hl,he⟩
    rw [(layout_iff.mp hl).2.2.1] at he
    exact he
  · intro he
    exact ⟨_,Nat.log2_le_self _,_,spacing_le _,_,bits_le _,_,threshold_le _,
      layout_iff.mpr ⟨rfl,rfl,rfl,rfl⟩,he⟩

def mag (w : Word) (k t y : ℕ) : Entry → Prop
  | .zero => False
  | .one => y = 0
  | .u | .minusU => uPos w k (2*k*sigma w.length w.length+2) y
  | .minusV => vPos w k (2*k*sigma w.length w.length+2) t y

def signedBit (w : Word) (k t r : ℕ) (e : Entry) : Prop :=
  (r = 0 ∧ (e = .minusU ∨ e = .minusV)) ∨ ∃ y ≤ r, r = y+1 ∧ mag w k t y e

theorem signedBit_iff (w : Word) (r : ℕ) (e : Entry) :
    signedBit w (spacing w.length) (threshold w.length-1) r e ↔
      digit (e.block w) r = true := by
  cases r with
  | zero => cases e <;> simp [signedBit,digit,Entry.block,Entry.values]
  | succ r =>
    have h (p : ℕ → Prop) : (∃ y ≤ r+1, r+1 = y+1 ∧ p y) ↔ p r := by
      constructor
      · rintro ⟨y,_,he,hp⟩
        exact Nat.succ.inj he ▸ hp
      · exact fun he => ⟨_,Nat.le_succ _,rfl,he⟩
    rw [signedBit,or_iff_right (fun he => Nat.succ_ne_zero _ he.1),h,digit]
    cases e with
    | zero => simp [mag,Entry.block,Entry.values]
    | one =>
      change r = 0 ↔ (1 : ℕ).testBit r = true
      rw [← pow_zero 2,Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]
    | u | minusU => exact uPos_iff w r
    | minusV => exact vPos_iff w r

/-- Expanding the finite cases for the component and denominator gives
four disjuncts. All other quantifiers are bounded natural indices. -/
def mark (mode : Bool) (d : ℕ) (w : Word) (j : ℕ) : Prop :=
  let n := w.length
  ∃ h ≤ n, ∃ k ≤ n+2, ∃ m ≤ 16384*(n+1)^4, ∃ t ≤ n,
    layout n h k m t ∧ ∃ i ≤ d, ∃ r ≤ m, ∃ row den : Bool,
      j = (m+1)*slot d row i den + r ∧ signedBit w k t r (entry mode d row i den)

private theorem address {d m j : ℕ} (hj : j < size d m) :
    ∃ (row den : Bool) (i : Fin (d+1)) (r : ℕ), r ≤ m ∧
      j = (m+1)*slot d row i.val den + r := by
  let u := j / (m+1)
  have hu : u < 4*(d+1) := by
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by rw [Nat.mul_comm]; exact hj)
  have he : ∃ (row den : Bool) (i : Fin (d+1)), slot d row i.val den = u := by
    by_cases h : u/2 < d+1
    · refine ⟨false,decide (u%2=1),⟨u/2,h⟩,?_⟩
      by_cases hh : u%2=1 <;> simp [slot,hh] <;> omega
    · refine ⟨true,decide (u%2=1),⟨u/2-(d+1),by omega⟩,?_⟩
      by_cases hh : u%2=1 <;> simp [slot,hh] <;> omega
  obtain ⟨row,den,i,hi⟩ := he
  refine ⟨row,den,i,j%(m+1),Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)),?_⟩
  rw [hi,add_comm]
  exact (Nat.mod_add_div _ _).symm

theorem output_bit (mode : Bool) (d : ℕ) (w : Word) (j : ℕ) :
    bitAt (output mode d w) j = true ↔ mark mode d w j := by
  constructor
  · intro he
    have hj : j < size d (bits w.length) := by
      by_contra! h
      rw [← output_length mode d w] at h
      simp [bitAt,List.getElem?_eq_none h] at he
    obtain ⟨row,den,i,r,hr,rfl⟩ := address hj
    rw [output_digit _ _ _ _ _ _ _ hr] at he
    exact ⟨_,Nat.log2_le_self _,_,spacing_le _,_,bits_le _,_,threshold_le _,
      layout_iff.mpr ⟨rfl,rfl,rfl,rfl⟩,i.val,Nat.le_of_lt_succ i.isLt,r,hr,row,den,rfl,
      (signedBit_iff _ _ _).mpr he⟩
  · rintro ⟨h,_,k,_,m,_,t,_,hl,i,hi,r,hr,row,den,rfl,he⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := layout_iff.mp hl
    let u : Fin (d+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    exact (output_digit mode d w row u den r hr).trans ((signedBit_iff _ _ _).mp he)

end PlanarHgas.FixedField.Shifted

namespace PlanarHgas.FixedField
open BitWords

theorem hlsProject_length_le (d : ℕ) (w : Word) :
    (hlsProject d w).length ≤ (16384*(w.length+1)^4 + 1)*(4*(d+1)) :=
  Shifted.output_length_le false d w

theorem centreProject_length_le (d : ℕ) (w : Word) :
    (centreProject d w).length ≤ (16384*(w.length+1)^4 + 1)*(4*(d+1)) :=
  Shifted.output_length_le true d w

theorem hlsProject_bit (d : ℕ) (w : Word) (j : ℕ) :
    bitAt (hlsProject d w) j = true ↔ Shifted.mark false d w j :=
  Shifted.output_bit false d w j

theorem centreProject_bit (d : ℕ) (w : Word) (j : ℕ) :
    bitAt (centreProject d w) j = true ↔ Shifted.mark true d w j :=
  Shifted.output_bit true d w j

theorem majority_iff_not_hls {d : ℕ} (hd : 0 < d) (w : Word) :
    majority w ↔ ¬ hls d (hlsProject d w) := by rw [hlsProject_spec hd,not_not]

theorem majority_iff_not_centre {d : ℕ} (hd : Odd d) (w : Word) :
    majority w ↔ ¬ centre d (centreProject d w) := by rw [centreProject_spec hd,not_not]

end PlanarHgas.FixedField
