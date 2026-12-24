import PlanarHgas.HermiteProjection

/-! Compile the nested elimination closure into a stack of pivot
columns. Building that stack is a right fold on a unary dimension. -/

namespace PlanarHgas.DenseRat.Binary

open BitModel Elimination Polynomial

variable {a : Coefs} {F : Coefs → Coefs} {N k m b : ℕ}

def pivots (F : Coefs → Coefs) (N : ℕ) : ℕ → List Coefs
  | 0 => []
  | k+1 =>
    let ws := pivots F N k
    project ws (F (basis (N-(k+1)))) :: ws

@[simp] theorem pivots_length (F : Coefs → Coefs) (N k : ℕ) :
    (pivots F N k).length = k := by
  induction k <;> simp_all only [pivots,List.length_cons,List.length_nil]

theorem pivots_path (F : Coefs → Coefs) (hk : k ≤ N) :
    Path N F (N-k) (project (pivots F N k)) := by
  induction k with
  | zero => exact Path.start
  | succ k ih =>
    have hp := ih (by omega)
    rw [show N-k = N-(k+1)+1 by omega] at hp
    exact hp.step

theorem pivots_bits (hs : Resources N m b F a) (hm : m ≤ b) (hk : k ≤ N) :
    bits (pivots F N k) ≤ k*(b*(2*b+5)+1) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hp := pivots_path F (show k ≤ N by omega)
    have h := hs.calls hp _ (.column (N-(k+1)) (by omega))
    have hb := coefs_bits (show Box b (project (pivots F N k) (F (basis (N-(k+1))))) from
      ⟨h.1.trans hm,h.2⟩)
    rw [pivots,bits_cons,Nat.succ_mul]
    have ht := ih (by omega)
    omega

theorem basis_fp : FP (fun v : Coefs => basis v.length) := by
  apply ((FP.const (0:ℚ)).map.append (FP.const [1])).congr
  intro v
  exact congrArg (fun l => l ++ [1]) (List.map_const (l := v) (b := (0:ℚ)))

variable {A : Type} [Width A] {f : A → Coefs → Coefs} {y v : A → Coefs} {p : ℕ[X]}

/-- A unary dimension, an executable operator and a certificate for
the vectors projected and recovered during the actual elimination. -/
structure Program (f : A → Coefs → Coefs) (y v : A → Coefs) (p : ℕ[X]) : Prop where
  op : FP (fun t : A × Coefs => f t.1 t.2)
  target : FP y
  clock : FP v
  dim : ∀ x, (v x).length ≤ p.eval (bits x)
  res : ∀ x, ∃ m ≤ p.eval (bits x),
    Resources (v x).length m (p.eval (bits x)) (f x) (y x)

def push (f : A → Coefs → Coefs) (v : A → Coefs)
    (t : A × ℚ × List Coefs) : List Coefs :=
  let ws := t.2.2
  let z := (v t.1).drop (ws.length+1)
  project ws (f t.1 (basis z.length)) :: ws

theorem Program.push_fp (hs : Program f y v p) : FP (push f v) := by
  have hz : FP (fun t : A × ℚ × List Coefs =>
      (v t.1).drop (t.2.2.length+1)) :=
    (hs.clock.comp FP.id.fst).drop (FP.id.snd.snd.length.nadd (.const 1))
  have hF := hs.op.comp (FP.id.fst.pair (basis_fp.comp hz))
  exact (project_fp.comp (FP.id.snd.snd.pair hF)).cons FP.id.snd.snd

omit [Width A] in
theorem push_eq (f : A → Coefs → Coefs) (v : A → Coefs) (x : A) (l : Coefs) :
    fold (push f v) x [] l = pivots (f x) (v x).length l.length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change push f v (x,z,fold (push f v) x [] l) = _
    rw [ih,push,List.length_cons,pivots]
    simp only [List.length_drop,pivots_length]

theorem Program.pivots_fp (hs : Program f y v p) :
    FP (fun x => pivots (f x) (v x).length (v x).length) := by
  apply (FP.reduce hs.clock (.const []) hs.push_fp (p*(coefsCost p+1)) ?_).congr
    (fun x => push_eq f v x _)
  intro x s h
  obtain ⟨m,hm,hr⟩ := hs.res x
  rw [push_eq,eval_mul,eval_add,eval_one]
  exact (pivots_bits hr hm h.length_le).trans
    (Nat.mul_le_mul (h.length_le.trans (hs.dim x)) (by simp [coefsCost]))

end PlanarHgas.DenseRat.Binary
