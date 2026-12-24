import PlanarHgas.HermiteBitModel

/-!
# Binary charges of dense long division

The same instrumented loop handles quotient and remainder. The first
uses the monomial product and adds one term on the return path. The
second uses the shifted scaled divisor. Erasure gives exactly the
original dense routines, including their treatment of trailing zeros.
-/

namespace PlanarHgas.DenseRat.Binary
open Subdivision LongDivision
open private remAux cancel cancel_degree from PlanarHgas.DenseRat
open private term term_degree quotAux from PlanarHgas.DenseDiv

variable {n j k : ℕ} {a b x : List ℚ}

private def correction (q : Bool) (x b : List ℚ) :=
  if q then mul (term x b) b else shift (deg x - deg b) (scale (lc x / lc b) b)

private def update (q : Bool) (x b : List ℚ) := sub x (correction q x b)

private theorem next_row (q : Bool) (h : Rows a b j x) (hx : lc x ≠ 0)
    (hb : lc b ≠ 0) (hle : deg b ≤ deg x) : Rows a b (j+1) (update q x b) := by
  have hx' := (lc_ne_zero_iff _).mp hx
  have hb' := (lc_ne_zero_iff _).mp hb
  cases q
  · exact h.next hx (Or.inl rfl) (cancel_degree x b hx' hb' hle)
  · exact h.next hx (Or.inr rfl) (term_degree x b hx' hb' hle)

/-- The eight input charges cover the degree and leading-coefficient
scans, comparisons, quotient of leading coefficients and shift amount.
Further charges use the actual intermediate lists. -/
private def divisionLoop (q : Bool) (b : List ℚ) : ℕ → List ℚ → List ℚ × ℕ
  | 0, _ => ([],0)
  | k+1, x =>
    let t := 8 * visit x b
    if lc x = 0 then ([],t)
    else if lc b = 0 ∨ deg x < deg b then (if q then [] else x,t)
    else
      let v := divisionLoop q b k (update q x b)
      (if q then add (term x b) v.1 else v.1,
        t + visit (term x b) b + visit x (correction q x b) + v.2 + visit (term x b) v.1)

private theorem loop_rem (b : List ℚ) (k : ℕ) (x : List ℚ) :
    (divisionLoop false b k x).1 = remAux b k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [divisionLoop,remAux]
    by_cases hx : lc x = 0
    · simp [hx]
    by_cases hd : lc b = 0 ∨ deg x < deg b
    · simp [hx,hd]
    simp only [if_neg hx,if_neg hd, Bool.false_eq_true,if_false,ih]
    rfl

private theorem loop_quot (hb : lc b ≠ 0) (k : ℕ) (x : List ℚ) :
    (divisionLoop true b k x).1 = quotAux b k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [divisionLoop,quotAux]
    by_cases hx : lc x = 0
    · simp [hx]
    by_cases hd : deg x < deg b
    · simp [hx,hd,hb]
    simp [hx,hd,hb,ih,update,correction]

def division (q : Bool) (a b : List ℚ) : List ℚ × ℕ :=
  if q ∧ lc b = 0 then ([],visit a b)
  else
    let v := divisionLoop q (trim b) (deg a + 1) a
    (if q then v.1 else trim v.1, 3 * visit a b + v.2 + visit v.1 v.1)

theorem division_rem (a b : List ℚ) : (division false a b).1 = rem a b := by
  simp [division,rem,loop_rem]

theorem division_quot (a b : List ℚ) : (division true a b).1 = quot a b := by
  by_cases hb : lc b = 0
  · simp [division,quot,hb]
  have ht : lc (trim b) ≠ 0 := (lc_ne_zero_iff _).mpr
    (by rw [poly_trim]; exact (lc_ne_zero_iff b).mp hb)
  simp [division,quot,hb,loop_quot ht]

def rowWidth (n : ℕ) := n + divisionBits n n

private theorem row_bound (h : Rows a b j x) (ha : Box n a) (hb : Box n b)
    (hne : lc b ≠ 0) : Box (rowWidth n) x := by
  obtain ⟨hr,hj,_⟩ := h.bound ha.len hb.len ha.fit.mem hb.fit.mem hne
  have ht := hr.mono (show rowCost n n j ≤ rowCost n n (n+1) by unfold rowCost; gcongr)
  refine ⟨?_,(Elimination.Fits.of_mem (by omega) ht.bits).mono (Nat.le_add_left _ _)⟩
  obtain ⟨_,_,_,h'⟩ := ht
  exact h'.len.trans (by unfold rowWidth divisionBits; omega)

private theorem term_box (hx : Box n x) (hb : Box n b) : Box (n+(n+n)) (term x b) :=
  (Box.singleton (hx.lead.div hb.lead)).shift
    ((Nat.sub_le _ _).trans ((deg_le_length _).trans hx.len))

private theorem corr_box (q : Bool) (hx : Box n x) (hb : Box n b) :
    Box (growth (n+(n+n))) (correction q x b) := by
  have hd := (Nat.sub_le (deg x) (deg b)).trans hx.data.degree
  cases q
  · exact ((hb.scale (hx.lead.div hb.lead)).shift hd).mono (by unfold growth; omega)
  exact (term_box hx hb).mul (hb.mono (by omega))

def partialWidth (n k : ℕ) := (k+1) * (n+(n+n)+1)
def divisionWidth (n : ℕ) :=
  let h := rowWidth n
  growth (h+(h+h)) + partialWidth h (n+1)

def divisionCharge (n : ℕ) := visitBound (divisionWidth n)
def divisionBound (n : ℕ) := (4 + 11*(n+1)) * divisionCharge n

private theorem row_le (n : ℕ) : rowWidth n ≤ divisionWidth n := by
  unfold divisionWidth
  dsimp only
  have := le_growth (rowWidth n + (rowWidth n + rowWidth n))
  omega

private theorem partial_le (hk : k ≤ n+1) :
    partialWidth (rowWidth n) k ≤ divisionWidth n := by
  apply le_trans _ (Nat.le_add_left _ _)
  unfold partialWidth
  gcongr

private theorem loop_bound (q : Bool) (hk : k ≤ n+1) (h : Rows a b j x)
    (ha : Box n a) (hb : Box n b) (hne : lc b ≠ 0) :
    Box (partialWidth (rowWidth n) k) (divisionLoop q b k x).1 ∧
    (divisionLoop q b k x).2 ≤ 11*k * divisionCharge n := by
  induction k generalizing j x with
  | zero =>
    rw [divisionLoop]
    exact ⟨Box.nil (by unfold partialWidth; positivity),Nat.zero_le _⟩
  | succ k ih =>
    have hx := row_bound h ha hb hne
    have hb' := hb.mono (show n ≤ rowWidth n from Nat.le_add_right _ _)
    have hX := hx.mono (row_le n)
    have hB := hb'.mono (row_le n)
    have hv : visit x b ≤ divisionCharge n := visit_le hX hB
    have hv' : 8 * visit x b ≤ 11 * (k+1) * divisionCharge n := by
      rw [Nat.mul_succ,Nat.add_mul]; omega
    rw [divisionLoop]
    dsimp only
    split
    · exact ⟨Box.nil (by unfold partialWidth; positivity),hv'⟩
    rename_i hx'
    split
    · refine ⟨?_,hv'⟩
      split
      · exact Box.nil (by unfold partialWidth; positivity)
      exact hx.mono (by unfold partialWidth; rw [Nat.succ_mul]; omega)
    rename_i hn
    have hstep := next_row q h hx' hne (le_of_not_gt (not_or.mp hn).2)
    obtain ⟨hu,hu'⟩ := ih (by omega) hstep
    have ht := term_box hx hb'
    have hT := ht.mono (show rowWidth n + (rowWidth n + rowWidth n) ≤ divisionWidth n from
      (le_growth _).trans (Nat.le_add_right _ _))
    have hC := (corr_box q hx hb').mono (show _ ≤ divisionWidth n from Nat.le_add_right _ _)
    have h₁ : visit (term x b) b ≤ divisionCharge n := visit_le hT hB
    have h₂ : visit x (correction q x b) ≤ divisionCharge n := visit_le hX hC
    have h₃ : visit (term x b) (divisionLoop q b k (update q x b)).1 ≤ divisionCharge n :=
      visit_le hT (hu.mono (partial_le (by omega)))
    constructor
    · split
      · exact (ht.add hu).mono (by unfold partialWidth; rw [Nat.succ_mul (k+1)]; omega)
      exact hu.mono (by unfold partialWidth; gcongr; omega)
    · rw [Nat.mul_succ 11,Nat.add_mul]
      omega

theorem division_bound (q : Bool) (ha : Box n a) (hb : Box n b) (hne : lc b ≠ 0) :
    Box (divisionWidth n) (division q a b).1 ∧ (division q a b).2 ≤ divisionBound n := by
  have ht : lc (trim b) ≠ 0 := (lc_ne_zero_iff _).mpr
    (by rw [poly_trim]; exact (lc_ne_zero_iff b).mp hne)
  have hk : deg a+1 ≤ n+1 := Nat.succ_le_succ ha.data.degree
  obtain ⟨hu,hu'⟩ := loop_bound q hk Rows.first ha hb.trim ht
  have hu'' := hu.mono (partial_le hk)
  have h₁ : visit a b ≤ divisionCharge n := by
    have hl := (show n ≤ rowWidth n from Nat.le_add_right _ _).trans (row_le n)
    exact visit_le (ha.mono hl) (hb.mono hl)
  have h₂ : visit (divisionLoop q (trim b) (deg a + 1) a).1
      (divisionLoop q (trim b) (deg a + 1) a).1 ≤ divisionCharge n := visit_le hu'' hu''
  rw [division,if_neg (fun h => hne h.2)]
  dsimp only
  refine ⟨by split; exact hu''; exact hu''.trim,?_⟩
  have h₃ := hu'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 11 hk))
  rw [divisionBound,Nat.add_mul]
  omega

end PlanarHgas.DenseRat.Binary
