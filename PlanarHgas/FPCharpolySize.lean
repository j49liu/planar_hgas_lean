import PlanarHgas.FPCharpolyTrace

/-! Bounds for powers and characteristic coefficients of integer matrices.
Rows of unequal length are padded with zeros or truncated to the row count. -/
namespace PlanarHgas.BitModel.Char
open DenseRat Polynomial Matrix
variable {n b : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}

abbrev Rows := List (List ℤ)
def entry (v : Rows) (i j : ℕ) := (v[i]?.getD [])[j]?.getD 0
def matrix (v : Rows) : Matrix (Fin v.length) (Fin v.length) ℤ :=
  Matrix.of fun i j => entry v i.val j.val
def table (A : Matrix (Fin n) (Fin n) ℤ) : Rows :=
  List.ofFn fun i => List.ofFn (A i)

@[simp] theorem table_length (A : Matrix (Fin n) (Fin n) ℤ) : (table A).length = n :=
  List.length_ofFn

theorem entry_table (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    entry (table A) i.val j.val = A i j := by
  simp [entry,table,i.isLt,j.isLt]

theorem matrix_table (A : Matrix (Fin n) (Fin n) ℤ) :
    (matrix (table A)).charpoly = A.charpoly := by
  let e := (Fin.castOrderIso (table_length A)).toEquiv
  rw [← Matrix.charpoly_reindex e]
  congr 1
  ext i j
  exact entry_table _ i j

theorem entry_bound (v : Rows) (i j : ℕ) : |entry v i j| ≤ (2:ℤ)^bits v := by
  have h : bits (entry v i j) ≤ bits v ∨ entry v i j = 0 := by
    by_cases hi : i < v.length
    · by_cases hj : j < v[i].length
      · left
        simp only [entry,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
        exact (bits_mem (List.getElem_mem _)).trans (bits_mem (List.getElem_mem _))
      · right; simp [entry,hi,hj]
    · right; simp [entry,hi]
  rcases h with h|h
  · rw [bits_int] at h
    rw [← Int.natCast_natAbs]
    have hv : (entry v i j).natAbs ≤ 2^bits v := (Nat.size_le.mp (by omega)).le
    exact_mod_cast hv
  · rw [h,abs_zero]; positivity

theorem power_bound (ha : ∀ i j, |A i j| ≤ (2:ℤ)^b) (k : ℕ) :
    ∀ i j, |(A^k) i j| ≤ (2:ℤ)^(k*(n+b)) := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero,Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    intro i j
    rw [pow_succ,Matrix.mul_apply,Nat.succ_mul,pow_add,pow_add _ n]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
      (abs_mul _ _).le.trans (mul_le_mul (ih i a) (ha a j) (abs_nonneg _) (by positivity)))).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
    have hn : (n : ℤ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    gcongr

theorem table_bits (ha : ∀ i j, |A i j| ≤ (2:ℤ)^b) :
    bits (table A) ≤ n*(n*(b+4)+1) := by
  have hb (i : Fin n) : bits (List.ofFn (A i)) ≤ n*(b+4) := by
    rw [show n*(b+4) = (List.ofFn (A i)).length * (b+1+2+1) by simp]
    apply list_bits_bound
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    have hh := ha i j
    rw [← Int.natCast_natAbs] at hh
    rw [bits_int]
    exact Nat.add_le_add_right ((Nat.size_le_size
      (show (A i j).natAbs ≤ 2^b by exact_mod_cast hh)).trans_eq Nat.size_pow) _
  apply (list_bits_bound (u := table A) (k := n*(b+4)) (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact hb i)).trans_eq
  rw [table_length]

private theorem root_bound (ha : ∀ i j, |A i j| ≤ (2:ℤ)^b) (z : ℂ)
    (hz : IsRoot (A.map (algebraMap ℤ ℂ)).charpoly z) :
    IsIntegral ℤ z ∧ ‖z‖ ≤ (2:ℝ)^(n+b) := by
  constructor
  · rw [Matrix.charpoly_map,IsRoot.def,eval_map_algebraMap] at hz
    exact ⟨A.charpoly,A.charpoly_monic,hz⟩
  let M := A.map (algebraMap ℤ ℂ)
  have hev : Module.End.HasEigenvalue (Matrix.toLin' M) z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin']
    exact hz
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball hev
  rw [mem_closedBall_iff_norm] at hi
  apply (norm_le_norm_sub_add z (M i i)).trans
  apply (add_le_add_left hi ‖M i i‖).trans
  rw [Finset.sum_erase_add _ (fun j => ‖M i j‖) (Finset.mem_univ _)]
  have hw (j : Fin n) : ‖M i j‖ ≤ (2:ℝ)^b := by
    change ‖(A i j : ℂ)‖ ≤ _
    rw [Complex.norm_intCast]
    exact_mod_cast ha i j
  apply (Finset.sum_le_sum (fun j _ => hw j)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add]
  have hn : (n : ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  gcongr

theorem charpoly_bound (ha : ∀ i j, |A i j| ≤ (2:ℤ)^b) (k : ℕ) :
    |A.charpoly.coeff k| ≤ (2:ℤ)^(n*(n+b+1)) := by
  let M := A.map (algebraMap ℤ ℂ)
  obtain ⟨m,f,hf⟩ := factorization M
  have hn := spectrum_card hf
  have hs (i : Fin m) (_ : i ∈ Finset.univ) :
      IsIntegral ℤ ((1:ℤ) * f i) ∧ ‖((1:ℤ) : ℂ) * f i‖ ≤ (2:ℝ)^(n+b) := by
    simp only [Int.cast_one,one_mul]
    apply root_bound ha
    rw [IsRoot.def,hf,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h := (scaled_product Finset.univ f (b := 1) (t := n+b)
    (by rw [abs_one]; exact one_le_pow₀ (by decide)) hs k).2
  simp only [Int.cast_one,one_mul,map_one,← hf,Finset.card_univ,← hn] at h
  unfold M at h
  rw [Matrix.charpoly_map,coeff_map] at h
  change ‖(A.charpoly.coeff k : ℂ)‖ ≤ _ at h
  rw [Complex.norm_intCast] at h
  exact_mod_cast h

end PlanarHgas.BitModel.Char
