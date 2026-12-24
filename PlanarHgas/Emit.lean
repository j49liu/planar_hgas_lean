import PlanarHgas.SlpCompile

/-! Append rational gates using absolute register numbers. The generator
does not evaluate register contents. A specification records validity,
retention of old registers, an upper bound for the number of new gates,
and a postcondition for the returned layout. -/

namespace PlanarHgas.Slp.Emit

structure Bank where
  size : ℕ
  code : Circuit size

def start : Bank := ⟨0, .one⟩
abbrev Gen (α : Type) := StateM Bank α

/-- Register i exists and contains x. -/
def Holds (s : Bank) (i : ℕ) (x : ℚ) :=
  ∃ k : Fin (s.size + 1), k.val = i ∧ s.code.val k = x

structure Ext (s t : Bank) : Prop where
  valid : s.code.Valid → t.code.Valid
  keep : ∀ {i x}, Holds s i x → Holds t i x

variable {s t u : Bank} {i j n m : ℕ} {x y : ℚ}
  {α β : Type} {c : Gen α} {P : α → Bank → Prop} {Q : β → Bank → Prop}

theorem Ext.refl (s : Bank) : Ext s s := ⟨id, fun h => h⟩

theorem Ext.trans (h : Ext s t) (g : Ext t u) : Ext s u :=
  ⟨fun hs => g.valid (h.valid hs), fun hx => g.keep (h.keep hx)⟩

theorem Holds.mono (hx : Holds s i x) (h : Ext s t) : Holds t i x := h.keep hx

theorem one (s : Bank) : Holds s 0 1 := by
  obtain ⟨n,p⟩ := s
  induction p with
  | one => exact ⟨0, rfl, rfl⟩
  | step p op i j ih =>
    obtain ⟨k,hk,hv⟩ := ih
    exact ⟨k.castSucc, hk, by simp only [Circuit.val, Fin.lastCases_castSucc, hv]⟩

structure Writes (s : Bank) (c : Gen α) (n : ℕ) (P : α → Bank → Prop) : Prop where
  ext : Ext s (c s).2
  cost : (c s).2.size ≤ s.size + n
  out : P (c s).1 (c s).2

def value (x : ℚ) (i : ℕ) (s : Bank) := Holds s i x

namespace Writes

theorem ret {a : α} (hp : P a s) : Writes s (pure a) 0 P :=
  ⟨Ext.refl _, le_rfl, hp⟩

theorem use (h : Holds s i x) : Writes s (pure i) 0 (value x) := ret h

theorem bind {f : α → Gen β} (h : Writes s c n P)
    (hf : ∀ a t, Ext s t → P a t → Writes t (f a) m Q) :
    Writes s (c >>= f) (n + m) Q := by
  have g := hf _ _ h.ext h.out
  exact ⟨h.ext.trans g.ext, g.cost.trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right h.cost m),
    g.out⟩

theorem weaken (h : Writes s c n P) (hn : n ≤ m) : Writes s c m P :=
  ⟨h.ext, h.cost.trans (Nat.add_le_add_left hn _), h.out⟩

theorem imp {P' : α → Bank → Prop} (h : Writes s c n P)
    (hh : ∀ a t, Ext s t → P a t → P' a t) : Writes s c n P' :=
  ⟨h.ext, h.cost, hh _ _ h.ext h.out⟩

end Writes

-- A total index conversion. Verified uses always select the original index.
def wire (s : Bank) (i : ℕ) : Fin (s.size + 1) :=
  if h : i < s.size + 1 then ⟨i,h⟩ else 0

theorem Holds.read (hx : Holds s i x) : s.code.val (wire s i) = x := by
  obtain ⟨k, rfl, hk⟩ := hx
  rw [wire, dif_pos k.isLt]
  exact hk

def gate (op : RatOp) (i j : ℕ) : Gen ℕ := fun s =>
  (s.size + 1, ⟨s.size + 1, s.code.step op (wire s i) (wire s j)⟩)

theorem gate_spec (op : RatOp) (hx : Holds s i x) (hy : Holds s j y)
    (hd : op = .div → y ≠ 0) :
    Writes s (gate op i j) 1 (value (op.apply x y)) := by
  refine ⟨⟨fun hv => ⟨hv, ?_⟩, ?_⟩, le_rfl, Fin.last _, rfl, ?_⟩
  · rw [hy.read]; exact hd
  · rintro _ _ ⟨k, rfl, hk⟩
    exact ⟨k.castSucc, rfl, by simp only [gate, Circuit.val, Fin.lastCases_castSucc, hk]⟩
  · simp only [gate, Circuit.val, Fin.lastCases_last, hx.read, hy.read]

theorem add (hx : Holds s i x) (hy : Holds s j y) :
    Writes s (gate .add i j) 1 (value (x+y)) := gate_spec .add hx hy (by simp)

theorem sub (hx : Holds s i x) (hy : Holds s j y) :
    Writes s (gate .sub i j) 1 (value (x-y)) := gate_spec .sub hx hy (by simp)

theorem mul (hx : Holds s i x) (hy : Holds s j y) :
    Writes s (gate .mul i j) 1 (value (x*y)) := gate_spec .mul hx hy (by simp)

theorem div (hx : Holds s i x) (hy : Holds s j y) (hd : y ≠ 0) :
    Writes s (gate .div i j) 1 (value (x/y)) := gate_spec .div hx hy (fun _ => hd)

def zero : Gen ℕ := gate .sub 0 0

theorem zero_spec (s : Bank) : Writes s zero 1 (value 0) := by
  simpa only [sub_self] using sub (one s) (one s)

/-- A final copy makes the selected register the output of the circuit. -/
def finish (c : Gen ℕ) : Bank :=
  let r := c start
  (gate .mul r.1 0 r.2).2

theorem Writes.finish_spec {c : Gen ℕ} (h : Writes start c n (value x)) :
    (finish c).code.Valid ∧ (finish c).size ≤ n + 1 ∧ (finish c).code.output = x := by
  have hv := h.ext.valid (show start.code.Valid from trivial)
  have hx : Holds (c start).2 (c start).1 x := h.out
  have he := mul hx (one _)
  refine ⟨he.ext.valid hv, ?_, ?_⟩
  · exact he.cost.trans (Nat.add_le_add_right (by simpa only [start, zero_add] using h.cost) 1)
  · simp only [finish, gate, Circuit.output, Circuit.val, Fin.lastCases_last, RatOp.apply,
      hx.read, (one _).read, mul_one]

variable {ι : Type} [DecidableEq ι] {is : List ι} {a : ι → ℚ}
  {f : ι → Gen ℕ} {r : ι → ℕ}

def Layout (is : List ι) (a : ι → ℚ) (r : ι → ℕ) (s : Bank) :=
  ∀ i ∈ is, Holds s (r i) (a i)

omit [DecidableEq ι] in
theorem Layout.mono (ha : Layout is a r s) (h : Ext s t) : Layout is a r t :=
  fun i hi => h.keep (ha i hi)

/-- Emit one computation per index, retaining the register numbers. -/
def table : List ι → (ι → Gen ℕ) → Gen (ι → ℕ)
  | [], _ => pure (fun _ => 0)
  | i :: js, f => do
    let r ← table js f
    let v ← f i
    pure (Function.update r i v)

theorem table_spec (hf : ∀ i ∈ is, ∀ t, Ext s t → Writes t (f i) n (value (a i))) :
    Writes s (table is f) (is.length * n) (Layout is a) := by
  induction is with
  | nil =>
    rw [table, List.length_nil, zero_mul]
    exact Writes.ret (by simp [Layout])
  | cons i js ih =>
    rw [table, List.length_cons, Nat.add_mul, one_mul]
    have ih' := ih (fun k hk => hf k (List.mem_cons_of_mem _ hk))
    apply ih'.bind
    intro r t ht hr
    apply (hf i (List.mem_cons_self) t ht).bind (m := 0)
    intro v u hu hv
    apply Writes.ret
    intro k hk
    by_cases he : k = i
    · subst k; rw [Function.update_self]; exact hv
    · rw [Function.update_of_ne he]
      exact hu.keep (hr k ((List.mem_cons.mp hk).resolve_left he))

def sum : List ι → (ι → Gen ℕ) → Gen ℕ
  | [], _ => zero
  | i :: js, f => do
    let w ← sum js f
    let v ← f i
    gate .add v w

theorem sum_spec (ho : is.Nodup) (hf : ∀ i ∈ is, ∀ t, Ext s t → Writes t (f i) n (value (a i))) :
    Writes s (sum is f) (is.length * (n + 1) + 1) (value (∑ i ∈ is.toFinset, a i)) := by
  induction is with
  | nil => simpa [sum] using zero_spec s
  | cons i js ih =>
    obtain ⟨hne, hn⟩ := List.nodup_cons.mp ho
    rw [sum, List.length_cons, List.toFinset_cons,
      Finset.sum_insert (fun h => hne (List.mem_toFinset.mp h))]
    have ih' := ih hn (fun k hk => hf k (List.mem_cons_of_mem _ hk))
    rw [show (js.length + 1) * (n + 1) + 1 = js.length * (n + 1) + 1 + (n + 1) by
      rw [Nat.add_mul, one_mul]; omega]
    apply ih'.bind
    intro w t ht hw
    apply (hf i List.mem_cons_self t ht).bind
    intro v u hu hv
    exact add hv (hu.keep hw)

end PlanarHgas.Slp.Emit
