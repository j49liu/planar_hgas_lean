import PlanarHgas.LatticeSeek
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The first vector of a reduced basis

A nonzero lattice vector whose projection vanishes is an integer multiple
of the first basis vector. Otherwise the projected vector belongs to the
projected lattice. The reduction test bounds the loss at that step by a
factor of two in squared length.
-/

namespace PlanarHgas.Lattice

variable {m n : ℕ}

private theorem proj_sum (x : Vec m) (f : Fin n → Vec m) (a : Fin n → ℚ) :
    proj x (∑ i, a i • f i) = ∑ i, a i • proj x (f i) := by
  let P : Vec m →ₗ[ℚ] Vec m :=
    { toFun := proj x
      map_add' := proj_add x
      map_smul' := proj_smul x }
  exact (map_sum P (fun i => a i • f i) Finset.univ).trans
    (Finset.sum_congr rfl (fun i _ => proj_smul x _ _))

/-- A family is independent exactly when its first vector is nonzero
and projecting along that vector leaves the tail independent. -/
private theorem independent_step (f : Fin (n+1) → Vec m) :
    LinearIndependent ℚ f ↔ f 0 ≠ 0 ∧
      LinearIndependent ℚ (fun i : Fin n => proj (f 0) (f i.succ)) := by
  constructor
  · intro h
    refine ⟨h.ne_zero 0, Fintype.linearIndependent_iff.mpr ?_⟩
    intro a ha i
    let w := ∑ j, a j • f j.succ
    have hw : proj (f 0) w = 0 := (proj_sum (f 0) (fun j => f j.succ) a).trans ha
    have he : w = mu (f 0) w • f 0 := sub_eq_zero.mp hw
    let b : Fin (n+1) → ℚ := Fin.cons (-mu (f 0) w) a
    have hb : ∑ j, b j • f j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [b, Fin.cons_zero, Fin.cons_succ, neg_smul]
      rw [← he]
      exact neg_add_cancel w
    simpa only [b, Fin.cons_succ] using Fintype.linearIndependent_iff.mp h b hb i.succ
  · rintro ⟨hx, h⟩
    refine Fintype.linearIndependent_iff.mpr ?_
    intro a ha
    rw [Fin.sum_univ_succ] at ha
    have hp := congrArg (proj (f 0)) ha
    rw [proj_add, proj_smul, proj_self, smul_zero, zero_add, proj_zero,
      proj_sum (f 0) (fun j => f j.succ) (fun j => a j.succ)] at hp
    have hz : ∀ i : Fin n, a i.succ = 0 :=
      Fintype.linearIndependent_iff.mp h (fun i => a i.succ) hp
    simp only [hz, zero_smul, Finset.sum_const_zero, add_zero] at ha
    exact Fin.cases ((smul_eq_zero.mp ha).resolve_right hx) hz

theorem gram_ofFn_pos_iff (f : Fin n → Vec m) :
    0 < gram (List.ofFn f) ↔ LinearIndependent ℚ f := by
  induction n with
  | zero => simp [gram]
  | succ n ih =>
    rw [List.ofFn_succ, gram_cons, List.map_ofFn, independent_step, ← ih]
    constructor
    · intro h
      exact ⟨fun he => (pos_of_mul_pos_left h (gram_nonneg _)).ne' (sqLen_eq_zero.mpr he),
        pos_of_mul_pos_right h (sqLen_nonneg _)⟩
    · rintro ⟨hx, ht⟩
      exact mul_pos (lt_of_le_of_ne (sqLen_nonneg _) (Ne.symm (mt sqLen_eq_zero.mp hx))) ht

theorem gram_pos_iff_independent {xs : List (Vec m)} :
    0 < gram xs ↔ LinearIndependent ℚ xs.get := by
  simpa only [List.ofFn_get] using gram_ofFn_pos_iff xs.get

theorem gram_pos_of_independent {xs : List (Vec m)} (h : LinearIndependent ℚ xs.get) :
    0 < gram xs := gram_pos_iff_independent.mpr h

variable {x v : Vec m} {xs : List (Vec m)}

/-- Independence forces a vector of the lattice on the first line to have
an integral coefficient on that line. -/
theorem lattice_on_line (hg : 0 < gram (x::xs)) (hv : v ∈ lattice (x::xs))
    (hz : proj x v = 0) : ∃ k : ℤ, v = k • x := by
  let f := (x::xs).get
  have hi : LinearIndependent ℚ f := gram_pos_iff_independent.mp hg
  have hf : f 0 = x := rfl
  have he : {z | z ∈ x::xs} = Set.range f := Set.ext (fun _ => List.mem_iff_get)
  rw [lattice, he, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨a,ha⟩ := hv
  have hq : ∑ i, (a i : ℚ) • f i = v := by
    simpa only [Int.cast_smul_eq_zsmul] using ha
  have hv' : v = mu x v • x := sub_eq_zero.mp hz
  let b : Fin (x::xs).length → ℚ := fun i => if i = 0 then mu x v else 0
  have hb : ∑ i, b i • f i = v := by simp [b, ite_smul, hf, ← hv']
  have h0 : (a 0 : ℚ) = mu x v := by
    simpa only [b, if_true] using Fintype.linearIndependent_iffₛ.mp hi
      (fun i => (a i : ℚ)) b (hq.trans hb.symm) 0
  refine ⟨a 0, ?_⟩
  rw [← Int.cast_smul_eq_zsmul ℚ, h0]
  exact hv'

theorem proj_mem_lattice (hv : v ∈ lattice (x::xs)) :
    proj x v ∈ lattice (xs.map (proj x)) := by
  unfold lattice at hv ⊢
  induction hv using Submodule.span_induction with
  | mem z hz =>
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [proj_self]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span (List.mem_map_of_mem hz)
  | zero =>
    rw [proj_zero]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    rw [proj_add]
    exact Submodule.add_mem _ hy hz
  | smul k z _ hz =>
    rw [proj_int]
    exact Submodule.smul_mem _ k hz

theorem Reduced.proj_tail (hr : Reduced (x::xs)) : Reduced (xs.map (proj x)) := by
  intro p y z t he
  obtain ⟨q, u, rfl, rfl, hu⟩ := List.map_eq_append_iff.mp he
  obtain ⟨a, w, rfl, rfl, hw⟩ := List.map_eq_cons_iff.mp hu
  obtain ⟨b, r, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hw
  have h := hr (x::q) a b r rfl
  simpa only [dropTest, residual_cons] using h

theorem Reduced.first {y : Vec m} (hr : Reduced (x::y::xs)) :
    sqLen x ≤ 2 * sqLen (proj x y) := by
  simpa [dropTest] using hr [] x y xs rfl

private theorem sqLen_int_multiple {k : ℤ} (hk : k ≠ 0) (x : Vec m) :
    sqLen x ≤ sqLen (k • x) := by
  have ha : 1 ≤ |(k : ℚ)| := by exact_mod_cast Int.one_le_abs hk
  have hsq : (1:ℚ)^2 ≤ (k:ℚ)^2 := sq_le_sq.mpr (by simpa using ha)
  rw [← Int.cast_smul_eq_zsmul ℚ, sqLen, sqLen, smul_dot, dot_smul, ← mul_assoc, ← sq]
  simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right hsq (sqLen_nonneg x)

/-- The loss in squared length is at most two for each vector after the first. -/
theorem reduced_short_tail {x v : Vec m} {xs : List (Vec m)}
    (hg : 0 < gram (x::xs)) (hr : Reduced (x::xs))
    (hv : v ∈ lattice (x::xs)) (hne : v ≠ 0) :
    sqLen x ≤ (2:ℚ)^xs.length * sqLen v := by
  by_cases hz : proj x v = 0
  · obtain ⟨k, hk⟩ := lattice_on_line hg hv hz
    have hk' : k ≠ 0 := by
      intro he
      exact hne (by rw [hk, he, zero_smul])
    have hle : sqLen x ≤ sqLen v := hk.symm ▸ sqLen_int_multiple hk' x
    exact hle.trans (le_mul_of_one_le_left (sqLen_nonneg _) (one_le_pow₀ (by norm_num)))
  have hp := proj_mem_lattice hv
  cases xs with
  | nil =>
    apply False.elim
    exact hz (by simpa [lattice] using hp)
  | cons y ys =>
    rw [gram_cons] at hg
    have ht := pos_of_mul_pos_right hg (sqLen_nonneg x)
    have hi := reduced_short_tail (x := proj x y) (xs := ys.map (proj x))
      ht hr.proj_tail hp hz
    rw [List.length_map] at hi
    rw [List.length_cons, pow_succ', mul_assoc]
    exact hr.first.trans (mul_le_mul_of_nonneg_left
      (hi.trans (mul_le_mul_of_nonneg_left (proj_le x v) (by positivity))) (by norm_num))
termination_by xs.length
decreasing_by subst xs; simp

theorem reduced_short {x : Vec m} {xs : List (Vec m)}
    (hg : 0 < gram (x::xs)) (hr : Reduced (x::xs))
    {v : Vec m} (hv : v ∈ lattice (x::xs)) (hne : v ≠ 0) :
    sqLen x ≤ (2:ℚ)^(x::xs).length * sqLen v := by
  apply (reduced_short_tail hg hr hv hne).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by simp)) (sqLen_nonneg _)

end PlanarHgas.Lattice
