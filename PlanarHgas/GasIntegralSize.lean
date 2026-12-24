import PlanarHgas.BitFields

/-! A quadratic output length bound for the field-to-integral transformation.
The sum of coefficient widths controls the product of denominators. Each
width includes a spare bit so addition is subadditive in this measure. -/

namespace PlanarHgas.GasInput
open BitWords DenseRat

def width (x : ℚ) : ℕ := max x.num.natAbs.size x.den.size + 1

def widths (xs : List ℚ) : ℕ := (xs.map width).sum

private theorem widths_cons (x : ℚ) (xs : List ℚ) :
    widths (x :: xs) = width x + widths xs := by simp [widths]

private theorem widths_append (xs ys : List ℚ) :
    widths (xs ++ ys) = widths xs + widths ys := by simp [widths]

private theorem length_le_widths (xs : List ℚ) : xs.length ≤ widths xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,widths_cons,width]
    omega

private theorem width_fraction (a b : ℤ) (hb : b ≠ 0) :
    width ((a : ℚ) / b) ≤ max a.natAbs.size b.natAbs.size + 1 := by
  rw [width, ← Rat.divInt_eq_div, Rat.num_divInt, Rat.den_divInt, if_neg hb]
  have ha := Int.natAbs_ediv_le_natAbs (b.sign * a) (b.gcd a)
  rw [Int.natAbs_mul, Int.natAbs_sign, if_neg hb, one_mul] at ha
  exact Nat.succ_le_succ (max_le_max
    (Nat.size_le.mpr (ha.trans_lt (Nat.lt_size_self _)))
    (Nat.size_le.mpr ((Nat.div_le_self _ _).trans_lt (Nat.lt_size_self _))))

private theorem width_add (x y : ℚ) : width (x + y) ≤ width x + width y := by
  let m := max x.num.natAbs.size x.den.size
  let n := max y.num.natAbs.size y.den.size
  have hx : x.num.natAbs < 2^m := Nat.size_le.mp (le_max_left _ _)
  have hy : y.num.natAbs < 2^n := Nat.size_le.mp (le_max_left _ _)
  have hd : x.den < 2^m := Nat.size_le.mp (le_max_right _ _)
  have he : y.den < 2^n := Nat.size_le.mp (le_max_right _ _)
  have ht : x + y = (↑(x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) : ℚ) /
      (↑((x.den : ℤ) * (y.den : ℤ)) : ℚ) := by
    conv_lhs => rw [← Rat.num_divInt_den x, ← Rat.num_divInt_den y]
    rw [Rat.divInt_add_divInt _ _ (by exact_mod_cast x.den_ne_zero)
      (by exact_mod_cast y.den_ne_zero), Rat.divInt_eq_div]
  rw [ht]
  refine (width_fraction _ _ (mul_ne_zero (by exact_mod_cast x.den_ne_zero)
    (by exact_mod_cast y.den_ne_zero))).trans ?_
  change _ ≤ m + 1 + (n + 1)
  rw [show m + 1 + (n + 1) = m + n + 1 + 1 by omega]
  refine Nat.succ_le_succ (max_le (Nat.size_le.mpr ?_) (Nat.size_le.mpr ?_))
  · apply (Int.natAbs_add_le _ _).trans_lt
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      pow_succ, pow_add, mul_two, mul_comm y.num.natAbs]
    exact Nat.add_lt_add (Nat.mul_lt_mul_of_lt_of_lt hx he)
      (Nat.mul_lt_mul_of_lt_of_lt hd hy)
  · rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, pow_succ, pow_add, mul_two]
    exact (Nat.mul_lt_mul_of_lt_of_lt hd he).trans_le (Nat.le_add_right _ _)

private theorem widths_add (xs ys : List ℚ) :
    widths (DenseRat.add xs ys) ≤ widths xs + widths ys := by
  induction xs generalizing ys with
  | nil => simp [DenseRat.add,widths]
  | cons x xs ih =>
    cases ys with
    | nil => simp [DenseRat.add,widths]
    | cons y ys =>
      rw [DenseRat.add, widths_cons, widths_cons, widths_cons]
      have := width_add x y
      have := ih ys
      omega

private theorem widths_scale {c : ℚ} (hc : c = 0 ∨ c = 1 ∨ c = -1) (xs : List ℚ) :
    widths (scale c xs) ≤ widths xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    change widths (c * x :: scale c xs) ≤ _
    rw [widths_cons, widths_cons]
    refine Nat.add_le_add ?_ ih
    rcases hc with rfl | rfl | rfl
    · rw [zero_mul, show width 0 = 2 by decide, width]
      have := Nat.size_pos.mpr x.den_pos
      omega
    · rw [one_mul]
    · simp [width, Rat.neg_num, Rat.neg_den]

private theorem widths_quadratic (xs : List ℚ) :
    widths (DenseRat.mul [1,0,1] xs) ≤ 3 * (widths xs + 2) := by
  have h1 := widths_scale (c := 1) (by simp) xs
  have h0 := widths_scale (c := 0) (by simp) xs
  have step (c : ℚ) (ys : List ℚ) (hc : widths (scale c xs) ≤ widths xs) :
      widths (DenseRat.mul (c :: ys) xs) ≤ widths xs + 2 + widths (DenseRat.mul ys xs) := by
    rw [DenseRat.mul]
    refine (widths_add _ _).trans ?_
    rw [widths_cons, show width 0 = 2 by decide]
    omega
  have ha := step 1 [] h1
  have hb := step 0 [1] h0
  have hd := step 1 [0,1] h1
  rw [show widths (DenseRat.mul [] xs) = 0 by rfl] at ha
  omega

private theorem widths_read {xs : List Word} {qs : List ℚ} (h : readRats xs = some qs) :
    widths qs ≤ (xs.map List.length).sum := by
  induction xs using readRats.induct generalizing qs with
  | case1 => simp [readRats] at h; subst qs; exact le_rfl
  | case2 => simp [readRats] at h
  | case3 u v xs ih =>
    cases hq : readRat u v with
    | none => simp [readRats,hq] at h
    | some q =>
      cases hy : readRats xs with
      | none => simp [readRats,hq,hy] at h
      | some ys =>
        simp [readRats,hq,hy] at h
        subst qs
        obtain ⟨a,b,ha,hb,hne,rfl⟩ := readRat_spec.mp hq
        have ha' := readInt_size ha
        have hb' := readInt_size hb
        have hq' := width_fraction a b hne
        have ht := ih hy
        simp only [widths_cons, List.map_cons, List.sum_cons]
        omega

private theorem splitField_lists {n : ℕ} {xs : List ℚ} {h : FieldData}
    (hs : splitField n xs = some h) :
    List.ofFn h.2.1 ++ List.ofFn h.2.2 = xs := by
  simp [splitField] at hs
  obtain ⟨⟨_,hl⟩,rfl⟩ := hs
  dsimp only
  apply List.ext_getElem
  · rw [List.length_append, List.length_ofFn, List.length_ofFn]
    omega
  intro i hi hj
  by_cases he : i < n+1
  · rw [List.getElem_append_left (by simpa using he), List.getElem_ofFn]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    simp only [List.length_ofFn]
    congr 1
    omega

/-- The bound uses the original input, even when its fractions are
unreduced, have negative denominators, or have leading zeros. -/
theorem readField_widths {w : Word} {h : FieldData} (he : readField w = some h) :
    widths (List.ofFn h.2.1) + widths (List.ofFn h.2.2) ≤ w.length := by
  cases hu : unpack w with
  | none => simp [readField,hu] at he
  | some ys =>
    cases ys with
    | nil => simp [readField,hu] at he
    | cons k ys =>
      cases hn : readNat k with
      | none => simp [readField,hu,hn] at he
      | some n =>
        cases hx : readRats ys with
        | none => simp [readField,hu,hn,hx] at he
        | some xs =>
          simp [readField,hu,hn,hx] at he
          rw [← widths_append, splitField_lists he, ← pack_unpack hu, length_pack,
            List.map_cons, List.sum_cons]
          have := widths_read hx
          omega

theorem common_le_widths (xs : List ℚ) : common xs ≤ 2 ^ widths xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [show common (x :: xs) = x.den * common xs by simp [common],
      widths_cons, pow_add]
    exact Nat.mul_le_mul (Nat.size_le.mp (by unfold width; omega)).le ih

/-- In a cleared coefficient, the numerator replaces its own denominator
in the common product. -/
theorem clear_size {xs : List ℚ} {z : ℤ} (hz : z ∈ clear (common xs) xs) :
    z.natAbs.size ≤ widths xs := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  obtain ⟨ys,zs,rfl⟩ := List.append_of_mem hx
  have he : common (ys ++ x :: zs) = x.den * (common ys * common zs) := by
    simp only [common, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [mul_left_comm]
  rw [he, Nat.mul_div_cancel_left _ x.den_pos, Int.natAbs_mul, Int.natAbs_natCast,
    widths_append, widths_cons, add_left_comm]
  apply Nat.size_le.mpr
  rw [pow_add, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.size_le.mp (by unfold width; omega))
    (Nat.mul_le_mul (common_le_widths ys) (common_le_widths zs)) (by positivity)

private theorem pack_cons_length (x : Word) (xs : List Word) :
    (pack (x::xs)).length = 2*x.length + 1 + (pack xs).length := by
  rw [pack, List.length_append, length_frame]

private theorem int_size {B : ℕ} (zs : List ℤ) (h : ∀ z ∈ zs, z.natAbs.size ≤ B) :
    (pack (intBlocks zs)).length ≤ zs.length * (2*(B+2)+1) := by
  induction zs with
  | nil => simp [intBlocks, pack]
  | cons z zs ih =>
    have ht := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hz := h z List.mem_cons_self
    change (pack (intWord z :: intBlocks zs)).length ≤ _
    rw [pack_cons_length, length_intWord, List.length_cons, Nat.succ_mul zs.length]
    omega

/-- For an input of length L, the two rational lists before clearing
denominators have total width at most 4L + 14. The header counts the
numerator slots and each signed integer has a separate frame. -/
def integralCost (L : ℕ) : ℕ :=
  let B := 4*L + 14
  2*(B+1)+1 + B*(2*(B+2)+1)

theorem clearPair_size {L : ℕ} {xs ys : List ℚ}
    (h : widths (xs ++ ys) ≤ 4*L + 14) :
    (pairBits (clearPair xs ys)).length ≤ integralCost L := by
  let B := 4*L + 14
  let c := common (xs ++ ys)
  have hl := (length_le_widths (xs ++ ys)).trans h
  have hn : (clear c xs).length.size ≤ B := by
    apply Nat.size_le.mpr
    rw [clear,List.length_map]
    rw [List.length_append] at hl
    exact (show xs.length ≤ B by unfold B; omega).trans_lt Nat.lt_two_pow_self
  have hz : (pack (intBlocks (clear c (xs ++ ys)))).length ≤ B*(2*(B+2)+1) := by
    refine (int_size _ (B := B) (fun _ hm => (clear_size hm).trans h)).trans ?_
    rw [clear, List.length_map]
    exact Nat.mul_le_mul_right _ hl
  change (pack (natWord (clear c xs).length :: intBlocks (clear c xs ++ clear c ys))).length ≤ _
  rw [show clear c xs ++ clear c ys = clear c (xs ++ ys) by simp [clear],
    pack_cons_length, length_natWord]
  exact Nat.add_le_add (by omega : 2*((clear c xs).length.size+1)+1 ≤ 2*(B+1)+1) hz

private theorem fixed_size (yes : Bool) (L : ℕ) :
    (pairBits (fixedPair yes)).length ≤ integralCost L := by
  apply clearPair_size
  apply le_trans (b := 8) _ (by omega)
  cases yes <;> decide

theorem rotatingPair_size {d L : ℕ} (a b : Fin (d+1) → ℚ)
    (h : widths (List.ofFn a) + widths (List.ofFn b) ≤ L) :
    (pairBits (rotatingPair a b)).length ≤ integralCost L := by
  have ha : widths (radialList a b) ≤ L + 2 := by
    refine (widths_add _ _).trans ?_
    rw [widths_cons, show width 0 = 2 by decide]
    omega
  have hb : widths (angularList a b) ≤ L + 2 := by
    unfold angularList DenseRat.sub DenseRat.neg
    refine (widths_add _ _).trans ?_
    have hneg := widths_scale (c := -1) (by simp) (0 :: List.ofFn a)
    rw [widths_cons, show width 0 = 2 by decide] at hneg
    omega
  unfold rotatingPair
  apply clearPair_size
  rw [widths_append]
  exact (Nat.add_le_add (widths_scale (by split <;> simp) _) (widths_quadratic _)).trans
    (by omega)

theorem reduce_size {d L : ℕ} (a b : Fin (d+1) → ℚ)
    (h : widths (List.ofFn a) + widths (List.ofFn b) ≤ L) :
    (pairBits (reduce a b)).length ≤ integralCost L := by
  unfold reduce
  split
  · split
    · exact fixed_size _ _
    · exact rotatingPair_size a b h
  · exact fixed_size _ _

end PlanarHgas.GasInput

namespace PlanarHgas.BitWords

/-- The field-to-integral map has quadratic output length on every bit
string, including malformed input and unreduced rational coefficients. -/
theorem gasToIntegral_length (w : Word) :
    (gasToIntegral w).length ≤ GasInput.integralCost w.length := by
  cases he : readField w with
  | none =>
    rw [gasToIntegral, he]
    exact GasInput.fixed_size _ _
  | some h =>
    rw [gasToIntegral, he]
    exact GasInput.reduce_size _ _ (GasInput.readField_widths he)

end PlanarHgas.BitWords
