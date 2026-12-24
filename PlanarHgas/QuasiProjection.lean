import PlanarHgas.FOQuasi
import PlanarHgas.FOScan
import PlanarHgas.QuasiFamilies

/-! The majority projection for odd weights. Reverse the order within
each component of the ordinary projection and replace the two fixed
denominators by q and p. Extra magnitude bits accommodate both weights.
The empty input maps to an invalid word with zero denominators. -/

namespace PlanarHgas.FixedQuasi
open FixedField BitWords Quasi Quasi.Input GasInput

def span (p q n : ℕ) := pad n + (p+q)

def divisor (p q d j : ℕ) := if d+1 ≤ j/2 then p else q

def source (d j : ℕ) :=
  let row := decide (d+1 ≤ j/2)
  let i := j/2 - if row then d+1 else 0
  FixedField.slot d row (d-i) false

def selectWire (p q d n j r : ℕ) : Wire n :=
  if n = 0 then .fixed false
  else if j%2 = 1 then .fixed (digit (false,divisor p q d j) r)
  else if r ≤ pad n then FixedField.wire d n ((pad n+1)*source d j+r)
  else .fixed false

def wire (p q d n i : ℕ) : Wire n :=
  selectWire p q d n (i/(span p q n+1)) (i%(span p q n+1))

def project (p q d : ℕ) (w : Word) : Word :=
  List.ofFn fun i : Fin (FixedField.size d (span p q w.length)) =>
    (wire p q d w.length i.val).eval w

theorem project_length (p q d : ℕ) (w : Word) :
    (project p q d w).length = FixedField.size d (span p q w.length) := List.length_ofFn

theorem project_length_le (p q d : ℕ) (w : Word) :
    (project p q d w).length ≤ (128*(w.length+1)^4+(p+q)+1)*(4*(d+1)) := by
  rw [project_length,FixedField.size,span]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.add_le_add_right (pad_le _) _))

theorem project_digit (p q d : ℕ) (w : Word) {j r : ℕ}
    (hj : j < 4*(d+1)) (hr : r ≤ span p q w.length) :
    bitAt (project p q d w) ((span p q w.length+1)*j+r) =
      (selectWire p q d w.length j r).eval w := by
  have hi : (span p q w.length+1)*j+r < FixedField.size d (span p q w.length) := by
    have h := Nat.mul_le_mul_left (span p q w.length+1) hj
    rw [Nat.mul_succ] at h
    unfold FixedField.size
    omega
  simp only [bitAt,project,List.getElem?_ofFn,dif_pos hi,Option.getD_some,wire,
    Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt (Nat.lt_succ_of_le hr),Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hr)]

private theorem extend_integer {u v : Word} {a b j k : ℕ} (hab : a ≤ b)
    (h : ∀ r ≤ b, bitAt v ((b+1)*k+r) =
      if r ≤ a then bitAt u ((a+1)*j+r) else false) :
    integer v b k = integer u a j := by
  have hz := h 0 (Nat.zero_le _)
  simp only [Nat.add_zero, Nat.zero_le, if_true] at hz
  rw [integer,integer,hz]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Circuits.FO.Serial.magnitude_bit,← Circuits.FO.Serial.magnitude_bit]
  by_cases hi : i < b
  · simp only [bitAt,List.getElem?_ofFn,dif_pos hi,Option.getD_some]
    have he := h (i+1) hi
    unfold bitAt at he
    rw [he]
    split <;> split <;> first | rfl | omega
  · have hi' : ¬ i < a := by omega
    simp [bitAt,hi,hi']

private theorem numerator {d : ℕ} (hd : 0 < d) (p q : ℕ) (w : Word)
    (hn : 0 < w.length) (row : Bool) (i : Fin (d+1)) :
    integer (project p q d w) (span p q w.length) (FixedField.slot d row (d-i.val) false) =
      projectedCoeffs d w row i := by
  have hu := read_project hd w
  have ha : FixedField.coefficients d (pad w.length) (FixedField.project d w) row i =
      projectedCoeffs d w row i := by
    rw [FixedField.read,width_of_size (FixedField.project_length d w)] at hu
    split at hu
    · obtain ⟨he,hf⟩ := Prod.mk.inj (Option.some.inj hu)
      cases row
      · exact congrFun he i
      · exact congrFun hf i
    · contradiction
  have hb : integer (FixedField.project d w) (pad w.length)
      (FixedField.slot d row i.val true) = 1 := by
    have he := FixedField.project_digit d w row i true
    simp only [label,if_true,Label.block] at he
    exact integer_of_digits (b := (false,1)) (Nat.one_lt_two_pow (pad_pos _).ne') he
  rw [← ha,coefficients,hb,div_one]
  apply extend_integer (show pad w.length ≤ span p q w.length from Nat.le_add_right _ _)
  intro r hr
  let j := FixedField.slot d row (d-i.val) false
  have hj : j < 4*(d+1) := slot_lt row false (⟨d-i.val,by omega⟩ : Fin (d+1))
  have he : j%2 ≠ 1 := by simp [j,FixedField.slot]
  have hs : source d j = FixedField.slot d row i.val false := by
    cases row <;> simp [source,j,FixedField.slot] <;> first | omega | split_ifs <;> omega
  rw [project_digit p q d w hj hr]
  change (selectWire _ _ _ _ j _).eval _ = _
  rw [selectWire,if_neg hn.ne',if_neg he,hs]
  split
  · rename_i hr'
    have hi := Nat.mul_le_mul_left (pad w.length+1) (slot_lt row false i)
    rw [Nat.mul_succ] at hi
    exact (FixedField.project_bit _ _ _ (by unfold FixedField.size; omega)).symm
  · rfl

private theorem denominator (p q d : ℕ) (w : Word) (row : Bool) (i : Fin (d+1)) :
    integer (project p q d w) (span p q w.length) (FixedField.slot d row i.val true) =
      if w.length = 0 then 0 else ((if row then p else q : ℕ) : ℚ) := by
  let c := if w.length = 0 then 0 else (if row then p else q)
  have hc : c < 2 ^ span p q w.length := by
    apply lt_of_le_of_lt _ Nat.lt_two_pow_self
    unfold c span
    split_ifs <;> omega
  have he : divisor p q d (FixedField.slot d row i.val true) = (if row then p else q) := by
    cases row <;> simp [divisor,FixedField.slot] <;> omega
  have ht : (FixedField.slot d row i.val true)%2 = 1 := by simp [FixedField.slot]
  rw [integer_of_digits (b := (false,c)) hc]
  · simp [signed,c]
  intro r hr
  rw [project_digit p q d w (slot_lt row true i) hr,selectWire,he,if_pos ht]
  by_cases hn : w.length = 0
  · cases r <;> simp [hn,c,Wire.eval,digit]
  · simp [hn,c,Wire.eval]


variable {p q δ d : ℕ}

private theorem row_eval (hd : 0 < d) (w : Word) (hn : 0 < w.length)
    (hw : width p q δ (project p q d w) = span p q w.length)
    (hs : ∀ row, count p q δ row = d+1) (row : Bool) (x y : ℝ) :
    let a := rowList p q δ (project p q d w) row
    dense d (fun i => (a.reverse[i.val]?.getD 0 : ℚ)) x y =
      dense d (realCoeffs (projectedCoeffs d w row)) x y / (if row then p else q : ℕ) := by
  intro a
  have hl : a.length = d+1 := (length_row ..).trans (hs row)
  have he (i : Fin (d+1)) :
      a.reverse[i.val]?.getD 0 = projectedCoeffs d w row i / (if row then p else q : ℕ) := by
    have hi : i.val < a.length := by omega
    have hr : d-i.val < count p q δ row := by rw [hs]; omega
    have hu : slot p q δ row = FixedField.slot d row := by
      funext j den
      simp [slot,FixedField.slot,hs]
    rw [List.getElem?_reverse hi,hl,Nat.add_sub_cancel]
    change (List.ofFn _)[d-i.val]?.getD _ = _
    rw [List.getElem?_ofFn,dif_pos hr,Option.getD_some,hu,hw,numerator hd p q w hn row i]
    have ht := denominator p q d w row (⟨d-i.val,by omega⟩ : Fin (d+1))
    simpa [hn.ne'] using congrArg (fun r => projectedCoeffs d w row i / r) ht
  simp only [dense,he,realCoeffs,Rat.cast_div,Rat.cast_natCast,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem project_spec (hp : Odd p) (hq : Odd q) (hc : p.Coprime q)
    (he : p+q+δ = p*q*(d+1)) (hd : Odd d) (w : Word) :
    qhgas p q δ (project p q d w) ↔ majority w := by
  obtain ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩⟩ := Data.positions hp.pos hq.pos hc he
  have hs (row : Bool) : count p q δ row = d+1 := by
    cases row
    · exact h₃
    · exact h₆
  have hb : blocks p q δ = 4*(d+1) := by rw [blocks,hs,hs]; omega
  have hw : width p q δ (project p q d w) = span p q w.length := by
    rw [width,hb]
    exact width_of_size (project_length ..)
  have den (row : Bool) (i : Fin (count p q δ row)) :
      integer (project p q d w) (width p q δ (project p q d w)) (slot p q δ row i.val true) =
        if w.length = 0 then 0 else ((if row then p else q : ℕ) : ℚ) := by
    rw [hw,slot,hs]
    exact denominator p q d w row ⟨i.val, by have := hs row; omega⟩
  by_cases hn : w.length = 0
  · apply iff_of_false _ (by simp [majority,hn])
    intro h
    let i : Fin (count p q δ false) := ⟨0,by rw [hs]; omega⟩
    exact h.1.2.2 false i (by rw [den,if_pos hn])
  have hv : valid p q δ (project p q d w) := by
    refine ⟨⟨hp.pos,hq.pos,hc⟩,⟨?_,?_⟩,?_⟩
    · rw [hw,span]
      exact lt_of_lt_of_le (pad_pos _) (Nat.le_add_right _ _)
    · rw [hw,hb,project_length]
      rfl
    · intro row i
      rw [den,if_neg hn]
      exact Nat.cast_ne_zero.mpr (by cases row; exact hq.pos.ne'; exact hp.pos.ne')
  let a := rowList p q δ (project p q d w) false
  let b := rowList p q δ (project p q d w) true
  have hu : value (fromList p q (p+δ) a) =
      pullback₁ p q (dense d (realCoeffs (projectedCoeffs d w false))) := by
    funext x y
    rw [value_fromList h₁ h₂ (show a.length = d+1 from (length_row ..).trans h₃)]
    simpa [a,pullback₁] using congrArg (fun z => y^(p-1)*z)
      (row_eval hd.pos w (Nat.pos_of_ne_zero hn) hw hs false (x^q) (y^p))
  have hv' : value (fromList p q (q+δ) b) =
      pullback₂ p q (dense d (realCoeffs (projectedCoeffs d w true))) := by
    funext x y
    rw [value_fromList h₄ h₅ (show b.length = d+1 from (length_row ..).trans h₆)]
    simpa [b,pullback₂] using congrArg (fun z => x^(q-1)*z)
      (row_eval hd.pos w (Nat.pos_of_ne_zero hn) hw hs true (x^q) (y^p))
  rw [qhgas,and_iff_right hv]
  change GAS (field (value (fromList p q (p+δ) a)) (value (fromList p q (q+δ) b))) ↔ _
  rw [hu,hv']
  obtain ⟨k,rfl⟩ := hd
  obtain ⟨hf,hg⟩ := projected_dense k w (Nat.pos_of_ne_zero hn)
  rw [hf,hg,majority,and_iff_right (Nat.pos_of_ne_zero hn),← vote_sum]
  exact (majority_quasi hp hq k (Nat.pos_of_ne_zero hn) (vote_bound w)).2.2

end PlanarHgas.FixedQuasi
