import PlanarHgas.MajorityBlocks

/-! Correctness of the binary projection from MAJORITY to HGAS at
every fixed positive odd degree. Ties count as majorities. -/

namespace PlanarHgas.FixedField
open BitWords GasInput

private noncomputable def term (d j : ℕ) (a : ℝ) (i : Fin (d+1)) :=
  if i.val = j then a else 0

private theorem dense_term (d j : ℕ) (hj : j ≤ d) (a x y : ℝ) :
    dense d (term d j a) x y = a * x^(d-j) * y^j := by
  rw [dense,Finset.sum_eq_single (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (d+1))]
  · simp [term]
  · intro i _ h
    have hi : i.val ≠ j := fun he => h (Fin.ext he)
    simp [term,hi]
  · simp

private theorem dense_add (d : ℕ) (a b : Fin (d+1) → ℝ) (x y : ℝ) :
    dense d (fun i => a i + b i) x y = dense d a x y + dense d b x y := by
  simp [dense,add_mul,Finset.sum_add_distrib]

private noncomputable def linearCoeffs (d : ℕ) (A B : ℝ) (i : Fin (d+1)) :=
  if i.val = 0 ∨ i.val = d-1 then A else if i.val = 1 ∨ i.val = d then B else 0

private theorem dense_linear (u : ℕ) (A B : ℝ) :
    dense (2*u+1) (linearCoeffs (2*u+1) A B) =
      fun x y => gasFactor u x y * (A*x + B*y) := by
  funext x y
  by_cases hu : u = 0
  · subst u
    simp [dense,linearCoeffs,Fin.sum_univ_two,gasFactor]
  let d := 2*u+1
  have he : linearCoeffs d A B = fun i =>
      term d 0 A i + term d 1 B i + term d (2*u) A i + term d d B i := by
    funext i
    unfold linearCoeffs term d
    split_ifs <;> first | omega | simp
  change dense d _ _ _ = _
  rw [he,dense_add,dense_add,dense_add,
    dense_term d 0 (Nat.zero_le _),dense_term d 1 (by unfold d; omega),
    dense_term d (2*u) (Nat.le_succ _),dense_term d d le_rfl]
  simp only [gasFactor,if_neg hu,d,Nat.add_sub_cancel,Nat.add_sub_cancel_left,Nat.sub_zero,
    Nat.sub_self,pow_zero,pow_succ]
  ring

private theorem projected_real {w : Word} (hn : 0 < w.length) (d : ℕ) (row : Bool) :
    realCoeffs (projectedCoeffs d w row) =
      linearCoeffs d (if row then 1 else -(Counting.a w.length (k w.length) (vote w) : ℝ))
        (if row then -(Counting.e w.length (k w.length) : ℝ)
          else (Counting.b w.length (k w.length) (threshold w.length) (vote w) : ℝ)) := by
  funext i
  simp [realCoeffs, projectedCoeffs, label, hn.ne', linearCoeffs]
  split_ifs <;> simp [Label.value,Label.block,signed]

/-- Reading the proposed output gives exactly the family in Theorem 5.4. -/
theorem projected_dense (u : ℕ) (w : Word) (hn : 0 < w.length) :
    let d := 2*u+1
    let a : ℝ := Counting.a w.length (k w.length) (vote w)
    let b : ℝ := Counting.b w.length (k w.length) (threshold w.length) (vote w)
    let e : ℝ := Counting.e w.length (k w.length)
    dense d (realCoeffs (projectedCoeffs d w false)) =
      (fun x y => gasFactor u x y * (-a*x + b*y)) ∧
    dense d (realCoeffs (projectedCoeffs d w true)) =
      (fun x y => gasFactor u x y * (x - e*y)) := by
  dsimp only
  rw [projected_real hn,projected_real hn,dense_linear,dense_linear]
  simp [sub_eq_add_neg]

theorem empty_dense (d : ℕ) :
    dense d (realCoeffs (projectedCoeffs d [] false)) = (fun x _ => x^d) ∧
    dense d (realCoeffs (projectedCoeffs d [] true)) = (fun _ y => y^d) := by
  have h (row : Bool) :
      realCoeffs (projectedCoeffs d [] row) = term d (if row then d else 0) 1 := by
    funext i
    simp [realCoeffs,projectedCoeffs,label,term]
    split_ifs <;> simp [Label.value,Label.block,signed]
  rw [h,h]
  constructor <;> funext x y
  · simpa using dense_term d 0 (Nat.zero_le _) 1 x y
  · simpa using dense_term d d le_rfl 1 x y

private theorem empty_not_gas {d : ℕ} (hd : 0 < d) :
    ¬ GAS (field (fun x _ => x^d) (fun _ y => y^d)) := by
  cases d with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | succ d =>
    intro hg
    have hp : ContDiff ℝ 1 (fun z : Plane => z.1^(d+1)) := contDiff_fst.pow _
    have hq : ContDiff ℝ 1 (fun z : Plane => z.2^(d+1)) := contDiff_snd.pow _
    have h := gas_radial_neg (P := fun x _ => x^(d+1)) (Q := fun _ y => y^(d+1))
      (k := d) (fun r x _ => mul_pow _ _ _) (fun r _ y => mul_pow _ _ _) hp hq hg 0
      (by simp [angular])
    norm_num [radial] at h

/-- A single projection covers all input lengths, including zero. -/
theorem project_spec {d : ℕ} (hd : Odd d) (w : Word) :
    hgas d (project d w) ↔ majority w := by
  obtain ⟨u,rfl⟩ := hd
  rw [hgas_of_read (read_project (d := 2*u+1) (by omega) w)]
  by_cases hn : 0 < w.length
  · obtain ⟨hp,hq⟩ := projected_dense u w hn
    rw [hp,hq,majority,and_iff_right hn,← vote_sum]
    exact majority_gas u hn (vote_bound w)
  · have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    rw [(empty_dense _).1,(empty_dense _).2]
    exact iff_of_false (empty_not_gas (Nat.succ_pos _)) (by simp [majority])

end PlanarHgas.FixedField
