import PlanarHgas.FPDenseLabel
import PlanarHgas.FPClear

/-! Euclidean integer gcd with a binary clock and clearance of the
two polynomial lists by an actual least common multiple. -/

namespace PlanarHgas.BitModel
open DenseRat DenseRat.Binary Polynomial

variable {A : Type} [Width A]

theorem FP.nsize {f : A → ℕ} (hf : FP f) : FP (fun x => (f x).size) :=
  (hf.width.nsub (.const 1)).congr (by simp [bits_nat])

theorem FP.nmax {f g : A → ℕ} (hf : FP f) (hg : FP g) : FP (fun x => max (f x) (g x)) := by
  apply ((hf.nle hg).cond hg hf).congr
  simp [max_def]

private def euclid (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 = 0 then s else (s.2%s.1,s.1)

private theorem euclid_fp : FP euclid := by
  apply ((FP.id.fst.neq (.const 0)).cond FP.id
    ((FP.id.snd.nmod FP.id.fst).pair FP.id.fst)).congr
  simp [euclid]

private theorem euclid_eq (x y k : ℕ) :
    (euclid^[k] (x,y)).2 = boundedGcd k x y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    by_cases hx : x = 0
    · rw [Function.iterate_fixed (show euclid (x,y) = (x,y) by simp [euclid,hx])]
      simp [boundedGcd,hx]
    · rw [Function.iterate_succ_apply]
      simp [boundedGcd,euclid,hx,ih]

private theorem euclid_bound (x y k : ℕ) :
    let s := euclid^[k] (x,y)
    s.1 ≤ max x y ∧ s.2 ≤ max x y := by
  induction k with
  | zero => exact ⟨le_max_left ..,le_max_right ..⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize euclid^[k] (x,y) = s at *
    obtain ⟨u,v⟩ := s
    by_cases h : u = 0
    · rw [show euclid (u,v) = (u,v) by simp [euclid,h]]
      exact ih
    · simp only [euclid,h,if_false]
      exact ⟨(Nat.mod_le _ _).trans ih.2,ih.1⟩

theorem natGcd_fp : FP (fun t : ℕ × ℕ => Nat.gcd t.1 t.2) := by
  have hj : FP (fun t : ℕ × ℕ => 2*t.1.size) := (FP.const 2).nmul FP.id.fst.nsize
  have hh : FP (fun t : ℕ × ℕ => euclid^[2*t.1.size] t) := by
    apply FP.iterate hj FP.id (euclid_fp.comp FP.id.snd) (C 2*X) (C 2*X)
    · rintro ⟨x,y⟩
      simp only [eval_mul,eval_C,eval_X,bits_pair,bits_nat]
      omega
    · rintro ⟨x,y⟩ k _
      let s := euclid^[k] (x,y)
      have h (v : ℕ) (hv : v ≤ max x y) : v.size ≤ x.size+y.size := by
        rcases le_max_iff.mp hv with h|h
        · exact (Nat.size_le_size h).trans (Nat.le_add_right ..)
        · exact (Nat.size_le_size h).trans (Nat.le_add_left ..)
      have hl := h s.1 (euclid_bound x y k).1
      have hr := h s.2 (euclid_bound x y k).2
      change bits (s.1,s.2) ≤ _
      simp only [eval_mul,eval_C,eval_X,bits_pair,bits_nat]
      omega
  apply hh.snd.congr
  rintro ⟨x,y⟩
  exact (euclid_eq x y _).trans (boundedGcd_eq x y le_rfl)

theorem natLcm_fp : FP (fun t : ℕ × ℕ => Nat.lcm t.1 t.2) :=
  (FP.id.fst.nmul FP.id.snd).ndiv natGcd_fp

private theorem commonLcm_dvd (a : Coefs) (d : ℕ) (h : ∀ x ∈ a, x.den ∣ d) :
    commonLcm a ∣ d := by
  induction a with
  | nil => exact one_dvd _
  | cons x a ih =>
    exact Nat.lcm_dvd (h x List.mem_cons_self) (ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx)))

theorem commonLcm_fp : FP commonLcm := by
  let step := fun (x : ℚ) (d : ℕ) => Nat.lcm x.den d
  have he (a : Coefs) : a.foldr step 1 = commonLcm a := by
    induction a with
    | nil => rfl
    | cons x a ih => rw [List.foldr_cons,ih]; rfl
  obtain ⟨p,hp⟩ := common_fp.output
  apply (FP.foldr (z := 1) (f := step)
    (natLcm_fp.comp (FP.id.fst.den.pair FP.id.snd)) p ?_).congr he
  intro a
  rw [he]
  apply le_trans _ (hp a)
  rw [bits_nat,bits_nat]
  exact Nat.add_le_add_right (Nat.size_le_size
    (Nat.le_of_dvd (common_pos a) (commonLcm_dvd a _ (fun _ h => dvd_common h)))) _

theorem integerPair_fp : FP integerPair := by
  have hc := commonLcm_fp.comp ((FP.id (A := Fraction)).fst.append FP.id.snd)
  exact (clear_fp.comp (hc.pair FP.id.fst)).pair (clear_fp.comp (hc.pair FP.id.snd))

end PlanarHgas.BitModel
