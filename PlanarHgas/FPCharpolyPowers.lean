import PlanarHgas.FPCharpolySize

/-! Each matrix power can be computed by repeated multiplication.
Every slot of every intermediate matrix obeys the entry bound. -/
namespace PlanarHgas.BitModel.Char
open DenseRat Polynomial Matrix

theorem sumZ : FP (fun l : List ℤ => l.sum) := by
  apply (rationalSum_fp.comp FP.id.incl.map).num.congr
  intro l
  rw [← Int.cast_list_sum,Rat.num_intCast]

theorem entry_fp : FP (fun t : Rows × ℕ × ℕ => entry t.1 t.2.1 t.2.2) :=
  (((FP.id.fst.getElem? FP.id.snd.fst).getD (.const [])).getElem? FP.id.snd.snd).getD
    (.const 0)

theorem dimension : Small (fun v : Rows => v.length) :=
  ⟨FP.id.length,X,fun _ => by rw [eval_X]; exact length_le _⟩

variable {A B : Type} [Width A] [HasFuel A] [Width B] {n : A → ℕ}

private theorem tab {f : A × ℕ → B} (hn : Small n) (hf : FP f) :
    FP (fun x => List.ofFn fun i : Fin (n x) => f (x,i.val)) := by
  obtain ⟨p,hp⟩ := hn.bound
  exact hn.fp.ofFn hf p hp

private theorem tab2 {f : (A × ℕ) × ℕ → ℤ} (hn : Small n) (hf : FP f) :
    FP (fun x => List.ofFn fun i : Fin (n x) =>
      List.ofFn fun j : Fin (n x) => f ((x,i.val),j.val)) :=
  tab hn (tab (hn.compFP FP.id.fst) hf)

def identity (v : Rows) := table (1 : Matrix (Fin v.length) (Fin v.length) ℤ)
def product (v u : Rows) : Rows :=
  List.ofFn fun i : Fin v.length => List.ofFn fun j : Fin v.length =>
    (List.ofFn fun k : Fin v.length =>
      entry u i.val k.val * entry v k.val j.val).sum

theorem identity_fp : FP identity := by
  have h : FP (fun t : (Rows × ℕ) × ℕ => if t.1.2 = t.2 then (1:ℤ) else 0) := by
    apply ((FP.id.fst.snd.neq FP.id.snd).cond (.const 1) (.const 0)).congr
    simp
  apply (tab2 dimension h).congr
  intro v
  rw [identity,table]
  congr 1
  funext i
  congr 1
  funext j
  simp only [Matrix.one_apply,Fin.ext_iff]

theorem product_fp : FP (fun x : Rows × Rows => product x.1 x.2) := by
  let T := Rows × Rows
  let I := ((T × ℕ) × ℕ) × ℕ
  have h := FP.id (A := I)
  have hu := entry_fp.comp (h.fst.fst.fst.snd.pair (h.fst.fst.snd.pair h.snd))
  have hv := entry_fp.comp (h.fst.fst.fst.fst.pair (h.snd.pair h.fst.snd))
  have hm := tab (dimension.compFP FP.id.fst.fst.fst) (hu.imul hv)
  exact tab2 (dimension.compFP FP.id.fst) (sumZ.comp hm)

theorem product_table (v : Rows) (M : Matrix (Fin v.length) (Fin v.length) ℤ) :
    product v (table M) = table (M * matrix v) := by
  simp only [product,table,List.sum_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show entry (List.ofFn fun i => List.ofFn (M i)) i.val k.val = M i k from entry_table M i k]
  rfl

theorem iterate_table (v : Rows) (k : ℕ) :
    (product v)^[k] (identity v) = table ((matrix v)^k) := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,product_table,pow_succ]

theorem matrix_bound (v : Rows) : ∀ i j, |matrix v i j| ≤ (2:ℤ)^bits v :=
  fun i j => entry_bound v i.val j.val

theorem power_fp {v : A → Rows} (hv : FP v) (hn : Small n) :
    FP (fun x => table ((matrix (v x))^(n x))) := by
  have hm := dimension.compFP hv
  have hb : Small (fun x => bits (v x)) := ⟨hv.width,hv.output⟩
  have hw := hn.mul (hm.add hb)
  obtain ⟨q,hq⟩ := (hm.mul ((hm.mul (hw.add (.const 4))).add (.const 1))).bound
  obtain ⟨p,hp⟩ := hn.bound
  have hf : FP (fun t : A × Rows => product (v t.1) t.2) :=
    product_fp.comp ((hv.comp FP.id.fst).pair FP.id.snd)
  apply (hn.fp.iterate (identity_fp.comp hv) hf p q hp ?_).congr
    (fun x => iterate_table (v x) (n x))
  intro x k hk
  change bits ((product (v x))^[k] (identity (v x))) ≤ _
  rw [iterate_table]
  exact (table_bits (power_bound (matrix_bound _) k)).trans (le_trans (by gcongr) (hq x))

def diagonalEntries (v : Rows) : List ℤ :=
  List.ofFn fun i : Fin v.length => entry v i.val i.val

theorem diagonalEntries_fp : FP diagonalEntries :=
  tab dimension (entry_fp.comp (FP.id.fst.pair (FP.id.snd.pair FP.id.snd)))

theorem diagonal_trace {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    (diagonalEntries (table M)).sum = M.trace := by
  rw [diagonalEntries,table_length,List.sum_ofFn]
  exact Finset.sum_congr rfl (fun i _ => entry_table M i i)

theorem trace_term : TermFP (fun v => powerTrace (matrix v)) := by
  intro T _ _ u k hu hk
  apply (sumZ.comp (diagonalEntries_fp.comp (power_fp hu hk))).incl.congr
  intro x
  rw [diagonal_trace]
  rfl

end PlanarHgas.BitModel.Char
