import PlanarHgas.CircuitHardness

/-! The common address space in Section 5. Each address supplies
two consecutive input positions, even if the wire is absent. An OR
of the presence flags handles gates with no incoming wires, since
majority rejects the empty word but accepts a nonempty tie. -/

namespace PlanarHgas.Circuits.Padding

open BitWords FixedField

variable {α G : Type} {n M D E : ℕ}

def slots (f : Bool → α) : List (Option α) → List α
  | [] => []
  | x :: xs => x.getD (f false) :: x.getD (f true) :: slots f xs

theorem slots_length (f : Bool → α) (xs : List (Option α)) :
    (slots f xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [slots,ih,Nat.mul_succ]

/-- The position rule uses one presence test and one bit of the address. -/
theorem slots_at (f : Bool → α) (xs : List (Option α)) (i : ℕ) (hi : i < xs.length)
    (b : Bool) : (slots f xs)[2*i+b.toNat]? = some (xs[i].getD (f b)) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => cases b <;> rfl
    | succ i =>
      rw [show 2*(i+1)+b.toNat = 2*i+b.toNat+1+1 by omega]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem count_slots (xs : List (Option Bool)) :
    (slots id xs).count true + (xs.filterMap id).length =
      2 * (xs.filterMap id).count true + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [id_eq] at ih
    cases x with
    | none => simp [slots]; omega
    | some b => cases b <;> simp [slots] <;> omega

private theorem present (xs : List (Option α)) :
    (∃ i, (xs.get i).isSome = true) ↔ ∃ x ∈ xs, x.isSome = true :=
  (List.exists_mem_iff_get (l := xs) (p := fun x => x.isSome = true)).symm

theorem majority_slots (xs : List (Option Bool)) :
    majority (xs.filterMap id) ↔ (∃ i, (xs.get i).isSome = true) ∧ majority (slots id xs) := by
  have he : (∃ i, (xs.get i).isSome = true) ↔ 0 < (xs.filterMap id).length := by
    rw [present,List.length_pos_iff,Ne,List.filterMap_eq_nil_iff]
    simp [Option.isSome_iff_ne_none,Ne]
  have hc := count_slots xs
  rw [majority,majority,slots_length,he]
  have hl := List.length_filterMap_le (f := id) (l := xs)
  omega

def gate (a : List (Option (Circuit G n))) (f : ∀ m, Circuit G m) : Circuit G n :=
  let v := slots Circuit.const a
  .fan .all 2 (fun j => if j.val = 0 then
    .fan .any a.length (fun i => .const (a.get i).isSome)
    else plug v.get (f v.length))

private theorem slot_values (g : G → Language) (w : Word) (a : List (Option (Circuit G n))) :
    List.ofFn (fun i => eval g w ((slots Circuit.const a).get i)) =
      slots id (a.map (Option.map (eval g w))) := by
  rw [show (fun i => eval g w ((slots Circuit.const a).get i)) =
      eval g w ∘ (slots Circuit.const a).get from rfl,← List.map_ofFn,List.ofFn_get]
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [slots,eval,ih]

theorem gate_eval (g : G → Language) (w : Word) (a : List (Option (Circuit G n)))
    {f : ∀ m, Circuit G m} (hf : ∀ u : Word, eval g u (f u.length) = true ↔ majority u) :
    eval g w (gate a f) = true ↔ majority ((a.filterMap id).map (eval g w)) := by
  let v := slots Circuit.const a
  have h : eval g w (plug v.get (f v.length)) = true ↔
      majority (slots id (a.map (Option.map (eval g w)))) := by
    rw [eval_plug]
    exact (eval_at hf List.length_ofFn).trans (by rw [slot_values])
  have hm := majority_slots (a.map (Option.map (eval g w)))
  rw [present] at hm
  have hs : (∃ x ∈ a.map (Option.map (eval g w)), x.isSome = true) ↔
      ∃ x ∈ a, x.isSome = true := by simp
  rw [List.filterMap_map,Function.id_comp,hs] at hm
  rw [List.map_filterMap]
  simp only [gate,eval,Op.eval,decide_eq_true_eq,Fin.forall_fin_two,Fin.val_zero,
    Fin.val_one, ↓reduceIte,one_ne_zero,present]
  exact (and_congr_right (fun _ => h)).trans hm.symm

private theorem slot_fits {a : List (Option (Circuit G n))}
    (ha : ∀ c, some c ∈ a → Fits M D c) : ∀ c ∈ slots Circuit.const a, Fits M D c := by
  induction a with
  | nil => simp [slots]
  | cons x a ih =>
    specialize ih (fun c hc => ha c (List.mem_cons_of_mem x hc))
    intro c hc
    simp only [slots,List.mem_cons] at hc
    cases x with
    | none =>
      rcases hc with rfl | rfl | h
      · exact .const
      · exact .const
      · exact ih _ h
    | some c' =>
      rcases hc with rfl | rfl | h
      · exact ha _ List.mem_cons_self
      · exact ha _ List.mem_cons_self
      · exact ih _ h

theorem gate_fits {a : List (Option (Circuit G n))} {f : ∀ m, Circuit G m}
    (ha : ∀ c, some c ∈ a → Fits M D c) (hn : a.length ≤ M) (hm : 2 ≤ M)
    (hf : Fits M E (f (2*a.length))) : Fits M (D+E+2) (gate a f) := by
  rw [← slots_length Circuit.const a] at hf
  refine .fan hm fun j => ?_
  split
  · exact .fan hn (fun _ => .const)
  · exact (hf.plug (a := (slots Circuit.const a).get)
      (fun i => slot_fits ha _ (List.get_mem _ i))).mono le_rfl (Nat.le_succ _)

theorem address_space (N : ℕ) : N < 2^(N.log2+1) ∧ 2^(N.log2+1) ≤ 2*(N+1) := by
  refine ⟨Nat.lt_log2_self,?_⟩
  by_cases h : N = 0
  · subst N
    decide
  rw [pow_succ]
  have := Nat.log2_self_le h
  omega

variable {F : Word → Word} {A : Language} {b : Bool}

theorem oracle_gate_eval (p : BitMap F) (h : Implements A F b)
    (w : Word) (a : List (Option (Circuit Unit n))) :
    eval (fun _ : Unit => A) w (gate a (p.ask b)) = true ↔
      majority ((a.filterMap id).map (eval (fun _ : Unit => A) w)) :=
  gate_eval _ _ _ (p.ask_eval h)

/-- The replacement depth depends only on the fixed reduction. The
port bound depends on the address space and prior bound M, without
counting the number of occupied slots. -/
theorem oracle_gate_fits (p : BitMap F) (b : Bool) {a : List (Option (Circuit Unit n))}
    (ha : ∀ c, some c ∈ a → Fits M D c) (hn : a.length ≤ M) :
    Fits (M + 2 + p.bound.eval (2*M)) (D+(p.depth+2)+2) (gate a (p.ask b)) := by
  apply gate_fits (fun c hc => (ha c hc).mono (by omega) le_rfl) (by omega) (by omega)
  exact (p.ask_fits b _).mono
    ((poly_mono p.bound (Nat.mul_le_mul_left 2 hn)).trans (Nat.le_add_left _ _)) le_rfl

end PlanarHgas.Circuits.Padding
