import PlanarHgas.EliminationResources
import PlanarHgas.DivisionHeight

/-!
# A binary arithmetic cost model for Hermite reduction

The unit of cost is a bit operation. Fixed width scans charge their
width. Schoolbook multiplication and binary long division charge one
linear scan for each input bit, with space for signs and carries.
The model uses upper charges throughout, including for trivial inputs.
Euclidean normalization is charged separately from a single division.
These are algorithmic charges, independent of the host Lean compiler.
-/

namespace PlanarHgas.DenseRat.Binary

open Subdivision Elimination

variable {n m b k : ℕ} {a x y : List ℚ}

/-- Euclidean algorithm with a bound on the number of divisions. -/
def boundedGcd : ℕ → ℕ → ℕ → ℕ
  | 0, _, y => y
  | j+1, x, y => if x = 0 then y else boundedGcd j (y%x) x

private theorem second_remainder (x y : ℕ) (hx : 0 < x) (hy : 0 < y % x) :
    2 * (x % (y%x)) < x := by
  have hl := Nat.mod_lt x hy
  have hr := Nat.mod_lt y hx
  by_cases h : 2 * (y%x) ≤ x
  · omega
  rw [Nat.mod_eq_sub_mod hr.le, Nat.mod_eq_of_lt (show x-y%x < y%x by omega)]
  omega

theorem boundedGcd_eq (x y : ℕ) (hx : x.size ≤ b) : boundedGcd (2*b) x y = x.gcd y := by
  induction b generalizing x y with
  | zero =>
    have he : x = 0 := by have := Nat.size_le.mp hx; simp at this; exact this
    simp [he,boundedGcd]
  | succ b ih =>
    rw [Nat.mul_succ,boundedGcd]
    by_cases hz : x = 0
    · simp [hz]
    rw [if_neg hz,boundedGcd,Nat.gcd_rec]
    by_cases hr : y%x = 0
    · simp [hr]
    rw [if_neg hr,Nat.gcd_rec (y%x)]
    apply ih
    have h := Nat.size_le.mp hx
    rw [pow_succ] at h
    have h' := second_remainder x y (by omega) (by omega)
    exact Nat.size_le.mpr (by omega)

/-- A binary scan takes at most 16 operations per position, allowing
comparison, carry, subtraction and update. The product or division of
two signed words uses at most b+2 scans of twice that width. -/
def wordCost (b : ℕ) := (b+2) * (16*(2*(b+2)))

/-- Raw fraction arithmetic takes up to three products and one addition.
Two divisions after the gcd reduce the fraction. We allow two further
scans for signs and zero tests. -/
def scalarCost (b : ℕ) :=
  let w := 2*b+2
  (8+2*w) * wordCost w

theorem normalization (x y : ℕ) (hx : x.size ≤ 2*b+2) :
    boundedGcd (2*(2*b+2)) x y = x.gcd y ∧
    (8+2*(2*b+2)) * wordCost (2*b+2) ≤ scalarCost b :=
  ⟨boundedGcd_eq x y hx,le_rfl⟩

theorem scalarCost_mono (h : n ≤ m) : scalarCost n ≤ scalarCost m := by
  unfold scalarCost wordCost
  dsimp only
  gcongr

/-- A box simultaneously bounds list length and the two reduced
components of every rational, including zeros beyond the list. -/
structure Box (n : ℕ) (x : List ℚ) : Prop where
  len : x.length ≤ n
  fit : Fits n x

def width (x : List ℚ) := x.length + 1 +
  (x.map fun q => max q.num.natAbs.size q.den.size).foldr max 0

theorem Box.width_le (h : Box n x) : width x ≤ n+n+1 := by
  have aux (y : List ℚ) (hy : ∀ z ∈ y, Sized n z) :
      (y.map fun q => max q.num.natAbs.size q.den.size).foldr max 0 ≤ n := by
    induction y with
    | nil => exact Nat.zero_le _
    | cons z y ih =>
      exact max_le (max_le (hy z List.mem_cons_self).1 (hy z List.mem_cons_self).2)
        (ih (fun w hw => hy w (List.mem_cons_of_mem z hw)))
  have := aux x h.fit.mem
  have := h.len
  unfold width
  omega

theorem width_box (x : List ℚ) : Box (width x) x := by
  refine ⟨by unfold width; omega,Fits.of_mem (by unfold width; omega) ?_⟩
  intro z hz
  have aux : max z.num.natAbs.size z.den.size ≤
      (x.map fun q => max q.num.natAbs.size q.den.size).foldr max 0 := by
    induction x with
    | nil => simp at hz
    | cons w x ih =>
      rcases List.mem_cons.mp hz with rfl|ht
      · exact le_max_left _ _
      · exact le_trans (ih ht) (le_max_right _ _)
  unfold width
  exact ⟨by omega,by omega⟩

theorem Box.mono (h : Box n x) (hn : n ≤ m) : Box m x :=
  ⟨h.len.trans hn,h.fit.mono hn⟩

theorem Box.nil (hn : 0 < n) : Box n [] :=
  ⟨Nat.zero_le _,Fits.of_mem hn (by simp)⟩

theorem Box.data (h : Box n x) : Data n n x := ⟨(deg_le_length _).trans h.len,h.fit⟩

theorem Box.trim (h : Box n x) : Box n (DenseRat.trim x) := by
  have hl (a : List ℚ) : (DenseRat.trim a).length ≤ a.length := by
    induction a with
    | nil => exact le_rfl
    | cons y a ih =>
      rw [DenseRat.trim]
      cases he : DenseRat.trim a with
      | nil => by_cases h : y = 0 <;> simp [h]
      | cons z zs => rw [he] at ih; exact Nat.succ_le_succ ih
  exact ⟨(hl x).trans h.len,h.fit.trim⟩

theorem Box.lead (h : Box n x) : Sized n (lc x) := by
  rw [← entry_lc]
  exact h.fit _

theorem Box.add (hx : Box n x) (hy : Box m y) : Box (n+m+1) (DenseRat.add x y) :=
  ⟨by rw [add_length]; have := hx.len; have := hy.len; omega,hx.fit.add hy.fit⟩

theorem Box.neg (hx : Box n x) : Box n (DenseRat.neg x) :=
  ⟨by simpa [DenseRat.neg,scale] using hx.len,hx.fit.neg⟩

theorem Box.sub (hx : Box n x) (hy : Box m y) : Box (n+m+1) (DenseRat.sub x y) :=
  hx.add hy.neg

theorem Box.scale (hx : Box n x) {c : ℚ} (hc : Sized m c) :
    Box (m+n) (DenseRat.scale c x) :=
  ⟨by simpa [DenseRat.scale] using hx.len.trans (Nat.le_add_left _ m),hx.fit.scale hc⟩

private theorem mul_length (a b : List ℚ) : (mul a b).length ≤ a.length + b.length := by
  induction a with
  | nil => simp [mul]
  | cons x a ih =>
    rw [mul,add_length,scale,List.length_map,List.length_cons,List.length_cons]
    omega

def growth (n : ℕ) := 2*n+2 + mulBits n n n

theorem growth_mono (h : n ≤ m) : growth n ≤ growth m := by
  unfold growth mulBits
  gcongr

theorem le_growth (n : ℕ) : n ≤ growth n := by unfold growth; omega

theorem Box.mul (hx : Box n x) (hy : Box n y) : Box (growth n) (DenseRat.mul x y) := by
  refine ⟨(mul_length _ _).trans ?_,(hx.fit.mul hy.fit).mono ?_⟩
  · have := hx.len; have := hy.len
    unfold growth; omega
  · apply le_trans _ (Nat.le_add_left _ _)
    unfold mulBits
    have := hx.len
    gcongr

open private weigh from PlanarHgas.DenseRat in
theorem Box.deriv (hx : Box n x) : Box (growth n) (DenseRat.deriv x) := by
    have hl (i : ℕ) (a : List ℚ) : (weigh i a).length = a.length := by
      induction a generalizing i with
      | nil => rfl
      | cons z a ih => rw [weigh,List.length_cons,ih,List.length_cons]
    refine ⟨?_,hx.data.deriv.fits.mono (by unfold growth; omega)⟩
    apply le_trans _ (hx.len.trans (le_growth n))
    cases x with
    | nil => exact le_rfl
    | cons z a => rw [deriv,hl,List.length_cons]; omega

/-- A padded charge for one dense list operation on inputs of width n.
Horner multiplication has n stages, each scaling n entries and adding
or copying at most 2n entries. Each of the other basic operations only
needs a bounded number of scans. -/
def listCost (n : ℕ) := 32*(n+2)^2 * scalarCost (growth n)

theorem listCost_mono (h : n ≤ m) : listCost n ≤ listCost m :=
  Nat.mul_le_mul (by gcongr) (scalarCost_mono (growth_mono h))

/-- Charge for an operation with two actual list arguments. -/
def visit (x y : List ℚ) := listCost (max (width x) (width y))

def visitBound (n : ℕ) := listCost (n+n+1)

theorem visit_le (hx : Box n x) (hy : Box n y) : visit x y ≤ visitBound n :=
  listCost_mono (max_le hx.width_le hy.width_le)

theorem Box.shift (hx : Box n x) (hi : k ≤ m) :
    Box (m+n) (DenseRat.shift k x) := by
  refine ⟨by simp only [DenseRat.shift,List.length_append,List.length_replicate]
             exact Nat.add_le_add hi hx.len,?_⟩
  have hp := (hx.fit 0).pos.trans_le (Nat.le_add_left n m)
  apply Fits.of_mem hp
  intro z hz
  simp only [DenseRat.shift,List.mem_append,List.mem_replicate] at hz
  rcases hz with ⟨_,rfl⟩|hz
  · exact Sized.zero.mono hp
  exact (hx.fit.mem _ hz).mono (Nat.le_add_left _ _)

theorem Box.singleton {q : ℚ} (h : Sized n q) : Box n [q] :=
  ⟨h.pos,Fits.of_mem h.pos (fun _ hz => (List.mem_singleton.mp hz).symm ▸ h)⟩

theorem Box.grow (h : Box n x) : Box (growth n) x := h.mono (le_growth _)

theorem Box.sub_grow (hx : Box n x) (hy : Box n y) :
    Box (growth n) (DenseRat.sub x y) :=
  (hx.sub hy).mono (by unfold growth; omega)

theorem Box.add_grow (hx : Box n x) (hy : Box n y) :
    Box (growth n) (DenseRat.add x y) :=
  (hx.add hy).mono (by unfold growth; omega)

theorem Box.scale_grow (hx : Box n x) {c : ℚ} (hc : Sized n c) :
    Box (growth n) (DenseRat.scale c x) :=
  (hx.scale hc).mono (by unfold growth; omega)

end PlanarHgas.DenseRat.Binary
