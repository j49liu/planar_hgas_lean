import PlanarHgas.FPLatticeSeek
import PlanarHgas.FPTraceLattice

/-! A bounded iteration for the relation lattice. The input gives a list
of signed binary integers and a unary budget parameter. The iteration
width bound uses the larger of the required bounds on lengths and norms,
so it holds even when the budget parameter is too small for reduction. -/
namespace PlanarHgas.BitModel.Relation
open Lattice Polynomial TraceTest DenseRat.Binary

def advanceRows (xs : MatrixList) := (update xs).getD xs

theorem advanceRows_fp : FP advanceRows := update_fp.getD FP.id

theorem iterate_eq {m : ℕ} {xs : List (Vec m)} (hi : ∀ z ∈ xs, Integral z)
    (hg : 0 < gram xs) (k : ℕ) : advanceRows^[k] (matrix xs) = matrix (run k xs) := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    have hs : advanceRows (matrix xs) = ((step xs).map matrix).getD (matrix xs) := by
      rw [advanceRows,update_eq hi hg]
    rw [run]
    cases he : step xs with
    | none =>
      rw [he] at hs
      exact Function.iterate_fixed hs _
    | some ys =>
      rw [he] at hs
      obtain ⟨_,hl,hg',_⟩ := step_spec he
      rw [Function.iterate_succ_apply,hs]
      exact ih (integral_of_lattice_eq hi hl) (by rwa [hg'])

def runBits (n : ℕ) := n * (rowBits (n+1) (loopBits n (2*n+1)+2)+1)

@[fun_prop] theorem runBits_poly : Poly runBits := by
  unfold runBits rowBits loopBits budget
  fun_prop

private theorem weight_bound {d n : ℕ} (w : Fin (d+1) → ℤ)
    (hw : bits (List.ofFn w) ≤ n) (i : Fin (d+1)) : |w i| ≤ 2^n := by
  have hz := (bits_mem (List.mem_ofFn.mpr ⟨i,rfl⟩ : w i ∈ List.ofFn w)).trans hw
  rw [bits_int] at hz
  have hs : (w i).natAbs ≤ 2^n := (Nat.size_le.mp (by omega)).le
  rw [← Int.natCast_natAbs]
  exact_mod_cast hs

private theorem run_width_aux {d n k : ℕ} (w : Fin (d+1) → ℤ)
    (hw : bits (List.ofFn w) ≤ n) (hk : k ≤ budget (List.ofFn w).length n) :
    bits (advanceRows^[k] (relationMatrix (List.ofFn w))) ≤ runBits n := by
  have hd := (length_le _).trans hw
  rw [List.length_ofFn] at hk hd
  have hb := rows_bound w (weight_bound w hw)
  have hu : k ≤ budget (rows w).length (2*n+1) := by
    rw [rows_length]
    apply hk.trans
    unfold budget
    gcongr
    omega
  have hy : ∀ y ∈ run k (rows w), VecSized (loopBits (d+1) (2*n+1)+2) y := by
    intro y h i
    obtain ⟨z,hz,hb'⟩ := run_coordinates (rows_integral w) hb hu y h i
    rw [hz]
    rw [rows_length,← Int.natCast_natAbs] at hb'
    have ha : z.natAbs ≤ 2^loopBits (d+1) (2*n+1) := by exact_mod_cast hb'
    exact int_cast_sized ((Nat.size_le_size ha).trans_eq Nat.size_pow)
  rw [relationMatrix_eq,iterate_eq (rows_integral w) (gram_pos_of_independent (rows_independent w))]
  apply (matrix_bits hy).trans
  rw [run_length,rows_length, show d+2=d+1+1 from rfl]
  unfold runBits rowBits loopBits budget
  gcongr

theorem run_width {a : List ℤ} {n k : ℕ} (hw : bits a ≤ n)
    (hk : k ≤ budget a.length n) :
    bits (advanceRows^[k] (relationMatrix a)) ≤ runBits n := by
  cases a with
  | nil =>
    have h : advanceRows (relationMatrix []) = relationMatrix [] := rfl
    rw [Function.iterate_fixed h]
    exact Nat.zero_le _
  | cons z a =>
    have he : List.ofFn (fun i : Fin (a.length+1) => (z::a).get i) = z::a :=
      List.ofFn_get (z::a)
    rw [← he] at hw hk ⊢
    exact run_width_aux _ hw hk

abbrev Weights := List ℤ × List Unit

def runQ (t : Weights) := advanceRows^[budget t.1.length t.2.length] (relationMatrix t.1)

theorem runQ_fp : FP runQ := by
  have hb : FP (fun t : Weights => budget t.1.length t.2.length) :=
    (FP.const 3).nmul (((FP.id.snd.length.nmul FP.id.fst.length).nmul FP.id.fst.length).nadd
      (.const 1))
  have hp : Poly (fun n => budget n n) := by unfold budget; fun_prop
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := runBits_poly
  apply hb.iterate (relationMatrix_fp.comp FP.id.fst) (advanceRows_fp.comp FP.id.snd) p q
  · intro t
    rw [← hp]
    change budget t.1.length t.2.length ≤ budget (bits t) (bits t)
    have ha : t.1.length ≤ bits t := (length_le _).trans (Nat.le_add_right ..)
    have hb' : t.2.length ≤ bits t := (length_le _).trans (Nat.le_add_left ..)
    unfold budget
    gcongr
  intro t k hk
  rw [← hq]
  apply run_width (n := bits t) (Nat.le_add_right _ _)
  apply hk.trans
  have hb' : t.2.length ≤ bits t := (length_le _).trans (Nat.le_add_left ..)
  unfold budget
  gcongr

end PlanarHgas.BitModel.Relation
