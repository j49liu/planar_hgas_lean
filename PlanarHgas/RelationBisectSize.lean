import PlanarHgas.RelationWeightsSize

/-! Sizes at the midpoint test of the relation algorithm. The Horner
bound counts only the possibly nonzero coefficient slots, so padding
a polynomial by high zeros does not increase the bound. -/

namespace PlanarHgas.TraceTest

open BitWords DenseRat Lattice Polynomial Sturm Subdivision

variable {s : Summand} {L M d b n : ℕ}

private theorem horner_size {a : List ℤ} {t : ℚ}
    (hc : ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^L)
    (hd : ∀ i, n ≤ i → (intPoly a).coeff i = 0) (ht : Sized M t) :
    Sized (1 + (L+2+M+1)*n) (value (asRat a) t) := by
  induction n generalizing a with
  | zero =>
    have he : intPoly a = 0 := by
      ext i
      rw [coeff_zero]
      exact hd i (Nat.zero_le _)
    have hv : value (asRat a) t = 0 := by
      apply Rat.cast_injective (α := ℝ)
      rw [value_eq, ← cast_intPoly, he]
      simp
    simpa only [hv, Nat.mul_zero, Nat.add_zero] using Sized.zero
  | succ n ih =>
    cases a with
    | nil => exact Sized.zero.mono (Nat.le_add_right _ _)
    | cons z a =>
      have hz : |z| ≤ (2:ℤ)^L := by simpa [coeff_intPoly] using hc 0
      have hz' : Sized (L+2) (z:ℚ) :=
        int_cast_sized (int_bits_of_abs (by exact_mod_cast hz))
      have hu := ih (a := a)
        (fun i => by simpa [coeff_intPoly] using hc (i+1))
        (fun i hi => by simpa [coeff_intPoly] using hd (i+1) (Nat.succ_le_succ hi))
      change Sized _ ((z:ℚ) + t * value (asRat a) t)
      exact (hz'.add (ht.mul hu)).mono (by rw [Nat.mul_succ]; omega)

/-- A suffix gives the actual accumulator after processing all its
coefficients from high degree to low degree. -/
theorem label_value_size (h : SummandBound L s) {t : ℚ} (ht : Sized M t) (j : ℕ) :
    Sized (1 + (L+2+M+1)*(L+1)) (value (asRat (s.2.1.drop j)) t) := by
  have he (i : ℕ) : (intPoly (s.2.1.drop j)).coeff i = (intPoly s.2.1).coeff (j+i) := by
    rw [coeff_intPoly,coeff_intPoly,List.getElem?_drop]
  apply horner_size _ _ ht
  · intro i
    rw [he]
    exact h.coeffs _
  · intro i hi
    rw [he]
    exact coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by omega))

def midpointBits (L d b : ℕ) := endpointBits L d b + endpointBits L d b + 1 + 2

/-- The two quarter points handle the exact-root branch. In the other
branch the last three rationals form the weight for the interval test. -/
theorem weight_midpoint_size (h : SummandBound L s) {k : ℕ}
    (hk : k ≤ coarse s + weightPrecision s d b) :
    let p := bisectLabel s.2.1 s.2.2.1 s.2.2.2 k
    let m := (p.1+p.2)/2
    let M := midpointBits L d b
    let E := endpointBits L d b
    (∀ j, Sized (1+(L+2+M+1)*(L+1)) (value (asRat (s.2.1.drop j)) m)) ∧
    Sized (E+M+1+2) ((p.1+m)/2) ∧ Sized (M+E+1+2) ((m+p.2)/2) ∧
    ∀ q ∈ [-(p.1*m),p.1+m,-1], Sized (E+M+1) q := by
  obtain ⟨hl,hr,hm⟩ := weight_bisect_size h hk
  refine ⟨label_value_size h hm, ((hl.add hm).div Sized.two),
    ((hm.add hr).div Sized.two), ?_⟩
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (hl.mul hm).neg.mono (Nat.le_succ _)
  · exact hl.add hm
  · exact Sized.one.neg.mono (Nat.succ_pos _)

theorem weight_count {x : ℝ} (hx : (labelOf s).represents x) (k : ℕ) :
    let p := bisectLabel s.2.1 s.2.2.1 s.2.2.2 k
    let c := intervalCount (asRat s.2.1) p.1 ((p.1+p.2)/2)
    c = 0 ∨ c = 1 := by
  obtain ⟨_,a,l,r⟩ := s
  let p := bisectLabel a l r k
  let m := (p.1+p.2)/2
  have hp := bisectLabel_spec (a := a) (l := l) (r := r) hx k
  have hv := (validLabel_spec a p.1 p.2).mpr ⟨x,hp⟩
  simp only [validLabel,decide_eq_true_eq] at hv
  have hlr := hv.1
  have ha : poly (asRat a) ≠ 0 := fun hz => (value_ne _ _).mp hv.2.1 (by simp [hz])
  have hmid : p.1 < m ∧ m < p.2 := by unfold m; constructor <;> linarith
  have hc := hv.2.2.2
  rw [intervalCount_spec ha hlr] at hc
  change intervalCount (asRat a) p.1 m = 0 ∨ intervalCount (asRat a) p.1 m = 1
  rw [intervalCount_spec ha hmid.1]
  have hs : ((poly (asRat a)).roots.toFinset.filter (fun t => t ∈ Set.Ioo (p.1 : ℝ) m)) ⊆
      ((poly (asRat a)).roots.toFinset.filter (fun t => t ∈ Set.Ioo (p.1 : ℝ) p.2)) := by
    intro t ht
    obtain ⟨hr',hl',hm'⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hr',hl',hm'.trans (by exact_mod_cast hmid.2)⟩
  have hsub := Finset.card_le_card hs
  omega

end PlanarHgas.TraceTest
