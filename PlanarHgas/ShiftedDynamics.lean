import PlanarHgas.ShiftedBlocks
import PlanarHgas.CentreFamily
import PlanarHgas.Arithmetic

/-! Fixed-degree binary reductions in Section 9. A single negation
of the oracle answer implements MAJORITY, including ties and empty input. -/

namespace PlanarHgas.FixedField
open BitWords GasInput

def hls (d : ℕ) (w : Word) : Prop :=
  ∃ a b, read d w = some (a,b) ∧
    Lyapunov (field (dense d (realCoeffs a)) (dense d (realCoeffs b)))

def centre (d : ℕ) (w : Word) : Prop :=
  ∃ a b, read d w = some (a,b) ∧
    Centre (field (dense d (realCoeffs a)) (dense d (realCoeffs b)))

theorem even_not_centre {d : ℕ} (hd : 0 < d) (he : Even d) (w : Word) : ¬ centre d w := by
  rintro ⟨a,b,_,hc⟩
  exact dense_even_not_centre hd he _ _ hc

namespace Shifted

private noncomputable def unitTerm (d j : ℕ) (a : ℝ) (i : Fin (d+1)) :=
  if i.val = j then a else 0

private theorem dense_term (d j : ℕ) (hj : j ≤ d) (a x y : ℝ) :
    dense d (unitTerm d j a) x y = a * x^(d-j) * y^j := by
  rw [dense,Finset.sum_eq_single (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (d+1))]
  · simp [unitTerm]
  · intro i _ h
    have hi : i.val ≠ j := fun he => h (Fin.ext he)
    simp [unitTerm,hi]
  · simp

private theorem dense_add (d : ℕ) (a b : Fin (d+1) → ℝ) (x y : ℝ) :
    dense d (fun i => a i + b i) x y = dense d a x y + dense d b x y := by
  simp [dense,add_mul,Finset.sum_add_distrib]

private noncomputable def linear (mode : Bool) (d : ℕ) (a b : ℝ) (i : Fin (d+1)) :=
  if i.val + 1 = d ∨ (mode ∧ i.val = 0) then a
  else if i.val = d ∨ (mode ∧ i.val = 1) then b else 0

private theorem coefficients_eq (mode : Bool) (w : Word) (d : ℕ) (row : Bool) :
    realCoeffs (coeffs mode d w row) =
      linear mode d (if row then 1 else (U w : ℝ)) (if row then -(U w : ℝ) else -(V w : ℝ)) := by
  funext i
  simp [realCoeffs,coeffs,entry,linear]
  split_ifs <;> simp [Entry.block,Entry.values,signed]

private theorem dense_hls (u : ℕ) (a b : ℝ) :
    dense (u+1) (linear false (u+1) a b) = fun x y => y^u * (a*x + b*y) := by
  funext x y
  have he : linear false (u+1) a b = fun i =>
      unitTerm (u+1) u a i + unitTerm (u+1) (u+1) b i := by
    funext i
    simp [linear,unitTerm]
    split_ifs <;> first | omega | simp
  rw [he,dense_add,dense_term _ _ (Nat.le_succ _),dense_term _ _ le_rfl]
  simp only [show u.succ - u = 1 by omega,Nat.sub_self,pow_zero,pow_succ]
  ring

private theorem dense_centre (u : ℕ) (a b : ℝ) :
    dense (2*u+1) (linear true (2*u+1) a b) = fun x y => gasFactor u x y * (a*x + b*y) := by
  funext x y
  by_cases hu : u = 0
  · subst u
    simp [dense,linear,Fin.sum_univ_two,gasFactor]
  let d := 2*u+1
  have he : linear true d a b = fun i =>
      unitTerm d 0 a i + unitTerm d 1 b i + unitTerm d (2*u) a i + unitTerm d d b i := by
    funext i
    simp only [linear,unitTerm,d,true_and]
    split_ifs <;> first | omega | simp
  change dense d _ _ _ = _
  rw [he,dense_add,dense_add,dense_add,
    dense_term d 0 (Nat.zero_le _),dense_term d 1 (by unfold d; omega),
    dense_term d (2*u) (Nat.le_succ _),dense_term d d le_rfl]
  simp only [gasFactor,if_neg hu,d,Nat.add_sub_cancel,Nat.add_sub_cancel_left,Nat.sub_zero,
    Nat.sub_self,pow_zero,pow_succ]
  ring

/-- The determinant is never zero, even on the empty input. -/
theorem determinant (w : Word) :
    (V w : ℝ) - (U w : ℝ)^2 ≠ 0 ∧
      (0 < (V w : ℝ) - (U w : ℝ)^2 ↔ ¬ majority w) := by
  by_cases hn : 0 < w.length
  · obtain ⟨hne,_,hpos⟩ := Counting.determinant (shift w.length) hn
      (show 0 < spacing w.length by unfold spacing; omega)
      (show 0 < threshold w.length by unfold threshold; omega) (vote_bound w)
    change shiftedDet (shift w.length) (A w) (B w) (E w.length) ≠ 0 at hne
    change 0 < shiftedDet (shift w.length) (A w) (B w) (E w.length) ↔ _ at hpos
    rw [shiftedDet,← U_eq w hn,← V_eq w hn] at hne hpos
    rw [vote_sum] at hpos
    constructor
    · exact_mod_cast hne
    · have he : 0 < (V w : ℝ) - (U w : ℝ)^2 ↔ w.count true < threshold w.length := by
        exact_mod_cast hpos
      rw [he,majority,threshold]
      omega
  · have he : w.length = 0 := by omega
    simp [majority,U,V,he]

theorem output_hls {d : ℕ} (hd : 0 < d) (w : Word) :
    hls d (output false d w) ↔ ¬ majority w := by
  cases d with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | succ u =>
    have h : ContDiff ℝ 1 (field (first u (U w) (V w)) (second u (U w))) := by
      unfold field first second
      fun_prop
    simp [hls,read_output false hd w]
    have he := (stable_iff_lyapunov h).symm.trans
      ((stable_iff_det_pos u (determinant w).1).trans (determinant w).2)
    rw [coefficients_eq,coefficients_eq,dense_hls,dense_hls]
    simpa [first, second, sub_eq_add_neg] using he

theorem output_centre {d : ℕ} (hd : Odd d) (w : Word) :
    centre d (output true d w) ↔ ¬ majority w := by
  obtain ⟨u,rfl⟩ := hd
  simp [centre,read_output true (d := 2*u+1) (by omega) w]
  rw [coefficients_eq,coefficients_eq,dense_centre,dense_centre]
  simpa [sub_eq_add_neg] using
    (centre_family_iff u (U w) (V w)).trans (determinant w).2

end Shifted

def hlsProject (d : ℕ) (w : Word) := Shifted.output false d w
def centreProject (d : ℕ) (w : Word) := Shifted.output true d w

theorem hlsProject_spec {d : ℕ} (hd : 0 < d) (w : Word) :
    hls d (hlsProject d w) ↔ ¬ majority w := Shifted.output_hls hd w

theorem centreProject_spec {d : ℕ} (hd : Odd d) (w : Word) :
    centre d (centreProject d w) ↔ ¬ majority w := Shifted.output_centre hd w

end PlanarHgas.FixedField
