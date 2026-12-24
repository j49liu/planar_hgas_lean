import PlanarHgas.Slp

/-! Compile rational arithmetic into shared pairs of integer registers. -/

namespace PlanarHgas.Slp

/-- A rational value is stored as two register numbers. -/
structure Pair (n : ℕ) where
  num : Fin (n + 1)
  den : Fin (n + 1)

variable {n : ℕ}

def Pair.swap (a : Pair n) : Pair n := ⟨a.den, a.num⟩

def Pair.last (n : ℕ) : Pair (n + 2) := ⟨(Fin.last (n + 1)).castSucc, Fin.last _⟩

def Pair.keep (a : Pair n) (k : ℕ) : Pair (n + k) :=
  ⟨Program.keep a.num k, Program.keep a.den k⟩

namespace Program

/-- No sign or coprimality restriction is placed on the denominator. -/
def Represents (p : Program n) (a : Pair n) (x : ℚ) : Prop :=
  p.val a.den ≠ 0 ∧ (p.val a.num : ℚ) / p.val a.den = x

/-- Addition and subtraction cost four gates each. -/
def combine (p : Program n) (op : Op) (a b : Pair n) : Program (n + 4) :=
  let u := p.step .mul a.num b.den
  let v := u.step .mul a.den.castSucc b.num.castSucc
  let w := v.step op (Fin.last _).castSucc (Fin.last _)
  w.step .mul a.den.castSucc.castSucc.castSucc b.den.castSucc.castSucc.castSucc

/-- Multiplication costs two gates. For division we swap the input registers
of the divisor before emitting these two gates. -/
def times (p : Program n) (a b : Pair n) : Program (n + 2) :=
  (p.step .mul a.num b.num).step .mul a.den.castSucc b.den.castSucc

theorem combine_old (p : Program n) (op : Op) (a b : Pair n) (i : Fin (n + 1)) :
    (p.combine op a b).val (keep i 4) = p.val i := by
  unfold combine
  exact (val_old _ _ _ _ i.castSucc.castSucc.castSucc).trans
    ((val_old _ _ _ _ i.castSucc.castSucc).trans
      ((val_old _ _ _ _ i.castSucc).trans (val_old _ _ _ _ i)))

theorem times_old (p : Program n) (a b : Pair n) (i : Fin (n + 1)) :
    (p.times a b).val (keep i 2) = p.val i := by
  exact (val_old _ _ _ _ i.castSucc).trans (val_old _ _ _ _ i)

variable {p : Program n} {a b : Pair n} {x y : ℚ}

theorem Represents.add (ha : p.Represents a x) (hb : p.Represents b y) :
    (p.combine .add a b).Represents (Pair.last (n + 2)) (x + y) := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  simp only [Represents, Pair.last, combine, val_new, val_old, Op.apply,
    Int.cast_add, Int.cast_mul]
  exact ⟨mul_ne_zero ha hb, (div_add_div _ _ (by exact_mod_cast ha) (by exact_mod_cast hb)).symm⟩

theorem Represents.sub (ha : p.Represents a x) (hb : p.Represents b y) :
    (p.combine .sub a b).Represents (Pair.last (n + 2)) (x - y) := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  simp only [Represents, Pair.last, combine, val_new, val_old, Op.apply,
    Int.cast_sub, Int.cast_mul]
  exact ⟨mul_ne_zero ha hb, (div_sub_div _ _ (by exact_mod_cast ha) (by exact_mod_cast hb)).symm⟩

theorem Represents.mul (ha : p.Represents a x) (hb : p.Represents b y) :
    (p.times a b).Represents (Pair.last n) (x * y) := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  simp only [Represents, Pair.last, times, val_new, val_old, Op.apply, Int.cast_mul]
  exact ⟨mul_ne_zero ha hb, (div_mul_div_comm _ _ _ _).symm⟩

theorem Represents.inv (ha : p.Represents a x) (hx : x ≠ 0) :
    p.Represents a.swap x⁻¹ := by
  obtain ⟨_, rfl⟩ := ha
  exact ⟨fun (h : p.val a.num = 0) => hx (by simp [h]), (inv_div _ _).symm⟩

theorem Represents.div (ha : p.Represents a x) (hb : p.Represents b y) (hy : y ≠ 0) :
    (p.times a b.swap).Represents (Pair.last n) (x / y) := by
  rw [div_eq_mul_inv]
  exact ha.mul (hb.inv hy)

end Program

end PlanarHgas.Slp
