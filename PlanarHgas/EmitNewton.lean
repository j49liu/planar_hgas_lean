import PlanarHgas.EmitInverse

/-! Binary integer constants, polynomial evaluation and matrix Newton steps.
Each iteration retains the full previous matrix as a register layout. -/

namespace PlanarHgas.Slp.Emit

variable {s : Bank}

def integer : ℕ → ℤ → Gen ℕ
  | 0, z => if z = 1 then pure 0 else if z = 0 then zero else do
      let v ← zero
      gate .sub v 0
  | τ + 1, z => do
      let v ← integer τ (z / 2)
      let w ← gate .add v v
      if z % 2 = 0 then pure w else gate .add w 0

theorem integer_spec (s : Bank) {τ : ℕ} {z : ℤ} (hz : |z| ≤ (2 : ℤ)^τ) :
    Writes s (integer τ z) (2*τ + 2) (value (z : ℚ)) := by
  induction τ generalizing z with
  | zero =>
    rw [pow_zero, abs_le] at hz
    have h : z = 1 ∨ z = 0 ∨ z = -1 := by omega
    rcases h with rfl | rfl | rfl
    · simpa [integer] using (Writes.use (one s)).weaken (by decide : 0 ≤ 2)
    · simpa [integer] using (zero_spec s).weaken (by decide : 1 ≤ 2)
    · norm_num [integer]
      apply (zero_spec s).bind (m := 1)
      intro v t _ hv
      simpa using sub hv (one t)
  | succ τ ih =>
    rw [pow_succ, abs_le] at hz
    have h := ih (z := z / 2) (abs_le.mpr (by omega))
    rw [integer, show 2 * (τ + 1) + 2 = 2 * τ + 2 + (1 + 1) by omega]
    apply h.bind
    intro v t _ hv
    apply (add hv hv).bind
    intro w u _ hw
    split
    · have he : ((z / 2 : ℤ) : ℚ) + (z / 2 : ℤ) = (z : ℚ) := by exact_mod_cast (by omega :
        z / 2 + z / 2 = z)
      rw [← he]
      exact (Writes.use hw).weaken (by decide)
    · have he : ((z / 2 : ℤ) : ℚ) + (z / 2 : ℤ) + 1 = (z : ℚ) := by exact_mod_cast
        (by omega : z / 2 + z / 2 + 1 = z)
      rw [← he]
      exact add hw (one u)

def half : Gen ℕ := do
  let d ← gate .add 0 0
  gate .div 0 d

theorem half_spec (s : Bank) : Writes s half 2 (value (1 / 2)) := by
  apply (add (one s) (one s)).bind (m := 1)
  intro d t _ hd
  rw [one_add_one_eq_two] at hd
  exact div (one t) hd (by norm_num)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (o : Order ι)
  {R V : Wires ι} {A B : Matrix ι ι ℚ}

def average (R V : Wires ι) : Gen (Wires ι) := do
  let a ← plus o R V
  let h ← half
  scale o h a

def averageCost (r : ℕ) := r*r + (2 + r*r)

theorem average_spec (ha : Stores A R s) (hb : Stores B V s) :
    Writes s (average o R V) (averageCost (Fintype.card ι)) (Stores ((1 / 2 : ℚ) • (A+B))) := by
  unfold averageCost
  apply (plus_spec o ha hb).bind
  intro r t _ hr
  apply (half_spec t).bind
  intro h u hu hh
  exact scale_spec o hh (hr.mono hu)

def newton (R : Wires ι) : ℕ → Gen (Wires ι)
  | 0 => pure R
  | k+1 => do
    let W ← newton R k
    let V ← inverse o W
    average o W V

def newtonCost (r k : ℕ) := k * (r * Fixed.inverseCost r + averageCost r)

theorem newton_spec (M : ℕ → Matrix ι ι ℚ) (h₀ : Stores (M 0) R s)
    (hd : ∀ k, (M k).det ≠ 0)
    (hs : ∀ k, M (k+1) = (1 / 2 : ℚ) • (M k + (M k)⁻¹)) (k : ℕ) :
    Writes s (newton o R k) (newtonCost (Fintype.card ι) k) (Stores (M k)) := by
  unfold newtonCost
  induction k with
  | zero =>
    rw [newton, zero_mul]
    exact Writes.ret h₀
  | succ k ih =>
    rw [newton, Nat.add_mul, one_mul, hs]
    apply ih.bind
    intro W t _ hW
    apply (inverse_spec o (hd k) hW).bind
    intro V u hu hV
    exact average_spec o (hW.mono hu) hV

def productCost (r : ℕ) := r*r*(r*2+1)

def power (R : Wires ι) : ℕ → Gen (Wires ι)
  | 0 => identity ι
  | k+1 => do
    let W ← power R k
    product o W R

theorem power_spec (ha : Stores A R s) (k : ℕ) :
    Writes s (power o R k) (1 + k * productCost (Fintype.card ι)) (Stores (A^k)) := by
  induction k with
  | zero =>
    rw [power, pow_zero, zero_mul, add_zero]
    exact identity_spec s
  | succ k ih =>
    rw [power, pow_succ, Nat.add_mul, one_mul, ← Nat.add_assoc]
    apply ih.bind
    intro W t ht hW
    exact product_spec o hW (ha.mono ht)

def poly (R : Wires ι) (n τ : ℕ) (a : ℕ → ℤ) : Gen (Wires ι) :=
  table (o.prod o).indices fun ij =>
    sum (Order.fin n).indices fun k => do
      let z ← integer τ (a k.val)
      let P ← power o R k.val
      gate .mul z (P ij)

def polyCost (r n τ : ℕ) :=
  r*r * (n * ((2*τ + 2 + ((1 + n * productCost r) + 1)) + 1) + 1)

theorem poly_spec (ha : Stores A R s) {n τ : ℕ} {a : ℕ → ℤ}
    (hc : ∀ i, |a i| ≤ (2 : ℤ)^τ) :
    Writes s (poly o R n τ a) (polyCost (Fintype.card ι) n τ)
      (Stores (∑ i : Fin n, (a i.val : ℚ) • A^i.val)) := by
  unfold polyCost
  apply matrix_spec
  intro i j t ht
  rw [Matrix.sum_apply, ← (Order.fin n).univ]
  let r := Fintype.card ι
  have hlen : (Order.fin n).indices.length = n := by simp [Order.length]
  apply Writes.weaken (n := (Order.fin n).indices.length *
    ((2*τ + 2 + ((1 + n * productCost r) + 1)) + 1) + 1) _ (by rw [hlen])
  apply sum_spec (Order.fin n).nodup
  intro k _ u hu
  apply (integer_spec u (hc k.val)).bind
  intro z v hv hz
  have hP := power_spec o (ha.mono (ht.trans (hu.trans hv))) k.val
  apply (hP.weaken (Nat.add_le_add_left (Nat.mul_le_mul_right _ k.isLt.le) 1)).bind
  intro P w hw hPw
  exact mul (hw.keep hz) (hPw i j)

end PlanarHgas.Slp.Emit
