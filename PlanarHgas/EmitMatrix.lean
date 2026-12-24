import PlanarHgas.Emit
import Mathlib.Data.Matrix.Basic

/-! Register layouts for matrix arithmetic. Traversal uses explicit lists
so code generation never needs a choice of enumeration. -/

namespace PlanarHgas.Slp.Emit

structure Order (ι : Type) where
  indices : List ι
  nodup : indices.Nodup
  complete : ∀ i, i ∈ indices

def Order.fin (n : ℕ) : Order (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

variable {ι κ : Type} {s t : Bank} {n m : ℕ}

def Order.prod (o : Order ι) (p : Order κ) : Order (ι × κ) :=
  ⟨o.indices ×ˢ p.indices, o.nodup.product p.nodup,
   fun ⟨i,j⟩ => List.mem_product.mpr ⟨o.complete i, p.complete j⟩⟩

abbrev Wires (ι : Type) := ι × ι → ℕ

def Registers (a : ι → ℚ) (r : ι → ℕ) (s : Bank) := ∀ i, Holds s (r i) (a i)

def Stores (A : Matrix ι ι ℚ) (r : Wires ι) (s : Bank) := ∀ i j, Holds s (r (i,j)) (A i j)

variable {a b : ι → ℚ} {r v : ι → ℕ} {A B : Matrix ι ι ℚ} {R V : Wires ι}

theorem Registers.mono (ha : Registers a r s) (h : Ext s t) : Registers a r t :=
  fun i => h.keep (ha i)

theorem Stores.mono (ha : Stores A R s) (h : Ext s t) : Stores A R t :=
  fun i j => h.keep (ha i j)

def column (R : Wires ι) (j : ι) (i : ι) := R (i,j)

theorem Stores.column (ha : Stores A R s) (j : ι) :
    Registers (fun i => A i j) (column R j) s := fun i => ha i j

variable [Fintype ι] [DecidableEq ι] (o : Order ι)

theorem Order.univ : o.indices.toFinset = Finset.univ :=
  Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (o.complete i))

omit [DecidableEq ι] in
theorem Order.length : o.indices.length = Fintype.card ι := by
  classical
  rw [← List.toFinset_card_of_nodup o.nodup, o.univ, Finset.card_univ]

theorem registers_spec {f : ι → Gen ℕ}
    (hf : ∀ i t, Ext s t → Writes t (f i) n (value (a i))) :
    Writes s (table o.indices f) (Fintype.card ι * n) (Registers a) := by
  rw [← o.length]
  exact (table_spec (is := o.indices) (fun i _ => hf i)).imp
    (fun _ _ _ h i => h i (o.complete i))

theorem matrix_spec {f : ι × ι → Gen ℕ}
    (hf : ∀ i j t, Ext s t → Writes t (f (i,j)) n (value (A i j))) :
    Writes s (table (o.prod o).indices f)
      (Fintype.card ι * Fintype.card ι * n) (Stores A) := by
  rw [← Fintype.card_prod]
  exact (registers_spec (o.prod o) (a := fun ij => A ij.1 ij.2)
    (f := f) (fun ij => hf ij.1 ij.2)).imp (fun _ _ _ h i j => h (i,j))

def dot (r v : ι → ℕ) := sum o.indices (fun i => gate .mul (r i) (v i))

theorem dot_spec (ha : Registers a r s) (hb : Registers b v s) :
    Writes s (dot o r v) (Fintype.card ι * 2 + 1) (value (∑ i, a i * b i)) := by
  have h := sum_spec (a := fun i => a i * b i)
    (f := fun i => gate .mul (r i) (v i)) o.nodup
    (fun i _ t ht => mul (ht.keep (ha i)) (ht.keep (hb i)))
  rw [o.univ, o.length] at h
  exact h

def product (R V : Wires ι) : Gen (Wires ι) :=
  table (o.prod o).indices (fun ij => dot o (fun k => R (ij.1,k)) (column V ij.2))

theorem product_spec (ha : Stores A R s) (hb : Stores B V s) :
    Writes s (product o R V) (Fintype.card ι * Fintype.card ι * (Fintype.card ι * 2 + 1))
      (Stores (A * B)) := by
  apply matrix_spec
  intro i j t ht
  rw [Matrix.mul_apply]
  exact dot_spec o (a := fun k => A i k) (r := fun k => R (i,k))
    (fun k => ht.keep (ha i k)) ((hb.column j).mono ht)

def plus (R V : Wires ι) : Gen (Wires ι) :=
  table (o.prod o).indices (fun ij => gate .add (R ij) (V ij))

theorem plus_spec (ha : Stores A R s) (hb : Stores B V s) :
    Writes s (plus o R V) (Fintype.card ι * Fintype.card ι) (Stores (A+B)) := by
  rw [← Nat.mul_one (Fintype.card ι * Fintype.card ι)]
  apply matrix_spec
  intro i j t ht
  exact add (ht.keep (ha i j)) (ht.keep (hb i j))

def scale (i : ℕ) (R : Wires ι) : Gen (Wires ι) :=
  table (o.prod o).indices (fun ij => gate .mul i (R ij))

theorem scale_spec {x : ℚ} {i : ℕ} (hx : Holds s i x) (ha : Stores A R s) :
    Writes s (scale o i R) (Fintype.card ι * Fintype.card ι) (Stores (x • A)) := by
  rw [← Nat.mul_one (Fintype.card ι * Fintype.card ι)]
  apply matrix_spec
  intro k j t ht
  exact mul (ht.keep hx) (ht.keep (ha k j))

def basisVector (j : ι) : Gen (ι → ℕ) := do
  let z ← zero
  pure (fun i => if i = j then 0 else z)

omit [Fintype ι] in
theorem basisVector_spec (s : Bank) (j : ι) :
    Writes s (basisVector j) 1 (Registers (fun i => if i = j then 1 else 0)) := by
  apply (zero_spec s).bind (m := 0)
  intro z t _ hz
  apply Writes.ret
  intro i
  dsimp only
  split
  · exact one t
  · exact hz

def identity (ι : Type) [DecidableEq ι] : Gen (Wires ι) := do
  let z ← zero
  pure (fun ij => if ij.1 = ij.2 then 0 else z)

omit [Fintype ι] in
theorem identity_spec (s : Bank) : Writes s (identity ι) 1 (Stores (1 : Matrix ι ι ℚ)) := by
  apply (zero_spec s).bind (m := 0)
  intro z t _ hz
  apply Writes.ret
  intro i j
  rw [Matrix.one_apply]
  dsimp only
  split
  · exact one t
  · exact hz

end PlanarHgas.Slp.Emit
