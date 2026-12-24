import PlanarHgas.EmitMatrix
import PlanarHgas.SlpFixedInverse

/-! Gate emission for the weighted pivot rule. Every register used at
a later stage is passed explicitly, without searching for its value. -/

namespace PlanarHgas.Slp.Emit
open Fixed

variable {ι : Type} [Fintype ι] [DecidableEq ι] (o : Order ι)
  {s : Bank} {A : Matrix ι ι ℚ} {R : Wires ι} {b x : ι → ℚ}
  {v w : ι → ℕ} {j : ι} {d : ℕ}

def pivotRow (R : Wires ι) (j : ι) :=
  table o.indices (fun k => dot o (column R j) (column R k))

theorem pivotRow_spec (ha : Stores A R s) (j : ι) :
    Writes s (pivotRow o R j) (Fintype.card ι * (Fintype.card ι * 2 + 1))
      (Registers (row A j)) := by
  apply registers_spec
  intro k t ht
  exact dot_spec o ((ha.column j).mono ht) ((ha.column k).mono ht)

def eliminate (a c p e : ℕ) : Gen ℕ := do
  let r ← gate .div c p
  let y ← gate .mul r e
  gate .sub a y

omit [Fintype ι] [DecidableEq ι] in
theorem eliminate_spec {a c p e : ℕ} {a' c' p' e' : ℚ} (ha : Holds s a a') (hc : Holds s c c')
    (hp : Holds s p p') (he : Holds s e e') (hne : p' ≠ 0) :
    Writes s (eliminate a c p e) 3 (value (a' - c' / p' * e')) := by
  apply (div hc hp hne).bind (m := 2)
  intro r t ht hr
  apply (mul hr (ht.keep he)).bind (m := 1)
  intro y u hu hy
  exact sub (hu.keep (ht.keep ha)) hy

def reduceMatrix (R : Wires ι) (j : ι) (w : ι → ℕ) :=
  table (o.prod o).indices (fun uv => eliminate (R uv) (R (uv.1,j)) (w j) (w uv.2))

theorem reduceMatrix_spec (ha : Stores A R s) (hw : Registers (row A j) w s)
    (hp : row A j j ≠ 0) :
    Writes s (reduceMatrix o R j w) (Fintype.card ι * Fintype.card ι * 3) (Stores (reduced A j)) := by
  apply matrix_spec
  intro u k t ht
  exact eliminate_spec (ht.keep (ha u k)) (ht.keep (ha u j)) (ht.keep (hw j)) (ht.keep (hw k)) hp

def reduceVector (R : Wires ι) (v : ι → ℕ) (j : ι) (w : ι → ℕ) (d : ℕ) :=
  table o.indices (fun u => eliminate (v u) (R (u,j)) (w j) d)

theorem reduceVector_spec (ha : Stores A R s) (hb : Registers b v s)
    (hw : Registers (row A j) w s) (hd : Holds s d (weighted A j b)) (hp : row A j j ≠ 0) :
    Writes s (reduceVector o R v j w d) (Fintype.card ι * 3) (Registers (reducedRhs A j b)) := by
  apply registers_spec
  intro u t ht
  exact eliminate_spec (ht.keep (hb u)) (ht.keep (ha u j)) (ht.keep (hw j)) (ht.keep hd) hp

def back (js : List ι) (j : ι) (w : ι → ℕ) (d : ℕ) (y : ι → ℕ) : Gen (ι → ℕ) := do
  let h ← sum js (fun k => gate .mul (w k) (y k))
  let a ← gate .sub d h
  let z ← gate .div a (w j)
  pure (Function.update y j z)

theorem back_spec {js : List ι} {y : ι → ℕ} (ho : js.Nodup) (hj : j ∉ js)
    (hs : SolvesOn A (insert j js.toFinset) x b) (hp : row A j j ≠ 0)
    (hw : Registers (row A j) w s) (hd : Holds s d (weighted A j b)) (hy : Layout js x y s) :
    Writes s (back js j w d y) (Fintype.card ι * 2 + 3) (Layout (j :: js) x) := by
  have hsum := sum_spec (a := fun k => row A j k * x k)
    (f := fun k => gate .mul (w k) (y k)) ho
    (fun k hk t ht => mul (ht.keep (hw k)) (ht.keep (hy k hk)))
  have hle : js.length ≤ Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup ho]
    exact Finset.card_le_univ _
  apply Writes.weaken (n := js.length * (1 + 1) + 1 + (1 + (1 + 0))) _ (by omega)
  apply hsum.bind
  intro h t ht hh
  apply (sub (ht.keep hd) hh).bind
  intro a u hu ha
  apply (div ha (hu.keep (ht.keep (hw j))) hp).bind
  intro z v hv hz
  apply Writes.ret
  intro k hk
  by_cases he : k = j
  · subst k
    rw [Function.update_self, recover hs (fun h => hj (List.mem_toFinset.mp h)) hp]
    exact hz
  · rw [Function.update_of_ne he]
    exact hv.keep (hu.keep (ht.keep (hy k ((List.mem_cons.mp hk).resolve_left he))))

/-- Eliminate in the order js, storing one copy of each weighted row. -/
def solve : List ι → Wires ι → (ι → ℕ) → Gen (ι → ℕ)
  | [], _, _ => pure (fun _ => 0)
  | j :: js, R, v => do
    let w ← pivotRow o R j
    let d ← dot o (column R j) v
    let U ← reduceMatrix o R j w
    let g ← reduceVector o R v j w d
    let y ← solve js U g
    back js j w d y

def stepCost (n : ℕ) := 5 * n^2 + 8 * n + 4

theorem solve_spec {js : List ι} (ho : js.Nodup) (h : Independent A js.toFinset)
    (hs : SolvesOn A js.toFinset x b) (ha : Stores A R s) (hb : Registers b v s) :
    Writes s (solve o js R v) (js.length * stepCost (Fintype.card ι)) (Layout js x) := by
  induction js generalizing A b R v s with
  | nil =>
    rw [solve, List.length_nil, zero_mul]
    exact Writes.ret (by simp [Layout])
  | cons j js ih =>
    obtain ⟨hj, ho⟩ := List.nodup_cons.mp ho
    have hj' : j ∉ js.toFinset := fun hmem => hj (List.mem_toFinset.mp hmem)
    rw [List.toFinset_cons] at h hs
    have hp := (pivot_pos h).ne'
    let n := Fintype.card ι
    rw [solve, List.length_cons,
      show (js.length + 1) * stepCost n = n * (n * 2 + 1) +
        ((n * 2 + 1) + (n * n * 3 + (n * 3 +
          (js.length * stepCost n + (n * 2 + 3))))) by unfold stepCost; ring]
    apply (pivotRow_spec o ha j).bind
    intro w s₁ h₁ hw
    apply (dot_spec o ((ha.column j).mono h₁) (hb.mono h₁)).bind
    intro d s₂ h₂ hd
    have ha₂ := ha.mono (h₁.trans h₂)
    have hw₂ := hw.mono h₂
    apply (reduceMatrix_spec o ha₂ hw₂ hp).bind
    intro U s₃ h₃ hU
    apply (reduceVector_spec o (ha₂.mono h₃) (hb.mono (h₁.trans (h₂.trans h₃)))
      (hw₂.mono h₃) (h₃.keep hd) hp).bind
    intro g s₄ h₄ hg
    apply (ih ho (independent_reduced h hj') (solves_reduced hs hj' hp) (hU.mono h₄) hg).bind
    intro y s₅ h₅ hy
    have tail := h₃.trans (h₄.trans h₅)
    exact back_spec ho hj hs hp (hw₂.mono tail) (tail.keep hd) hy

def invColumn (R : Wires ι) (j : ι) : Gen (ι → ℕ) := do
  let e ← basisVector j
  solve o o.indices R e

theorem invColumn_spec (hd : A.det ≠ 0) (ha : Stores A R s) (j : ι) :
    Writes s (invColumn o R j) (Fixed.inverseCost (Fintype.card ι))
      (Registers (fun i => A⁻¹ i j)) := by
  have h := independent_of_det hd
  have hs := inverse_column hd j
  rw [← o.univ] at h hs
  apply Writes.weaken (n := 1 + o.indices.length * stepCost (Fintype.card ι))
  · apply (basisVector_spec s j).bind
    intro e t ht he
    exact (solve_spec o o.nodup h hs (ha.mono ht) he).imp
      (fun _ _ _ hy i => hy i (o.complete i))
  · have hpos := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨j⟩)
    rw [o.length]
    unfold stepCost Fixed.inverseCost
    ring_nf
    omega

private def columns (R : Wires ι) : List ι → Gen (Wires ι)
  | [] => pure (fun _ => 0)
  | j :: js => do
    let W ← columns R js
    let a ← invColumn o R j
    pure (fun ik => if ik.2 = j then a ik.1 else W ik)

private theorem columns_spec (hd : A.det ≠ 0) (ha : Stores A R s) (js : List ι) :
    Writes s (columns o R js) (js.length * Fixed.inverseCost (Fintype.card ι))
      (fun W t => ∀ j ∈ js, Registers (fun i => A⁻¹ i j) (column W j) t) := by
  induction js with
  | nil =>
    rw [columns, List.length_nil, zero_mul]
    exact Writes.ret (by simp)
  | cons j js ih =>
    rw [columns, List.length_cons, Nat.add_mul, one_mul]
    apply ih.bind
    intro W t ht hW
    apply (invColumn_spec o hd (ha.mono ht) j).bind (m := 0)
    intro a u hu h
    apply Writes.ret
    intro k hk i
    by_cases he : k = j
    · subst k; simpa only [column, if_true] using h i
    · simpa only [column, if_neg he] using hu.keep (hW k ((List.mem_cons.mp hk).resolve_left he) i)

/-- Compute each column once and reuse all its entries. -/
def inverse (R : Wires ι) : Gen (Wires ι) := columns o R o.indices

theorem inverse_spec (hd : A.det ≠ 0) (ha : Stores A R s) :
    Writes s (inverse o R)
      (Fintype.card ι * Fixed.inverseCost (Fintype.card ι)) (Stores A⁻¹) := by
  have h := columns_spec o hd ha o.indices
  rw [o.length] at h
  exact h.imp (fun _ _ _ hw i j => hw j (o.complete j) i)

end PlanarHgas.Slp.Emit
