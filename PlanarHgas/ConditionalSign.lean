import PlanarHgas.ApproxSize
import PlanarHgas.BitAlgHeight
import PlanarHgas.BitStability

/-!
# Conditional sign decision from separation

Only this module assumes a lower bound of 2^(-q(L)) on nonzero input
values. No such bound is used in the exact equality test. The extra
precision pays for the number of terms and the sizes of their weights.
-/
namespace PlanarHgas.BitWords
open DenseRat Subdivision Polynomial

variable {w : Word} {b : ℚ} {ts : List Summand} {x : ℝ} {L : ℕ}

def Separated (q : ℕ[X]) : Prop :=
  ∀ (w : Word) (b : ℚ) (ts : List Summand) (x : ℝ), readAlg w = some (b,ts) →
    (algInput b ts).hasValue x → x ≠ 0 → 1 / (2:ℝ)^(q.eval w.length) ≤ |x|

def precisionFor (L k : ℕ) := L + L + (k+2)

def estimate (b : ℚ) (ts : List Summand) (m : ℕ) : ℚ :=
  b + (ts.map (fun t => t.1 * approx t m)).sum

private theorem expand (ts : List Summand) (m : ℕ) :
    (ts.map (fun t => t.1 * approx t m)).sum =
      ∑ i : Fin ts.length, (ts.get i).1 * approx (ts.get i) m := by
  induction ts with
  | nil => simp
  | cons x xs ih =>
    erw [List.map_cons,List.sum_cons,ih,Fin.sum_univ_succ
      (fun i : Fin (xs.length+1) => ((x::xs).get i).1 * approx ((x::xs).get i) m)]
    rfl

private theorem weight_le {c : ℚ} (hc : Sized L c) : |(c : ℝ)| ≤ 2^L := by
  rw [Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg c.den : (0:ℝ) ≤ c.den)]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast c.den_pos)).trans ?_
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast (Nat.size_le.mp hc.1).le

theorem estimate_error (hw : readAlg w = some (b,ts)) (hx : (algInput b ts).hasValue x)
    (k : ℕ) :
    |(estimate b ts (precisionFor w.length k) : ℝ) - x| ≤ 1 / 2^(k+2) := by
  obtain ⟨_,hl,ht⟩ := readAlg_bound hw
  let L := w.length
  let m := precisionFor L k
  obtain ⟨y,hy,he⟩ := hx
  change x = (b : ℝ) + ∑ i : Fin ts.length, ((ts.get i).1 : ℝ) * y i at he
  rw [estimate,expand,he,Rat.cast_add,Rat.cast_sum,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i : Fin ts.length, (2:ℝ)^L * (1 / 2^m) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [Rat.cast_mul,← mul_sub,abs_mul]
      exact mul_le_mul (weight_le (ht (ts.get i) (ts.get_mem i)).weight)
        (approx_spec (t := ts.get i) (hy i) m).le (abs_nonneg _) (by positivity)
    _ = (ts.length:ℝ) * (2^L * (1 / 2^m)) := by simp
    _ ≤ (2:ℝ)^L * (2^L * (1 / 2^m)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl.trans Nat.lt_two_pow_self.le)
        (by positivity)
    _ = _ := by
      unfold m precisionFor
      rw [pow_add _ (L+L),pow_add]
      field_simp


private theorem compare_gap {u e : ℝ} (he : 0 < e) (hu : |u-x| ≤ e)
    (hx : x ≠ 0 → 4*e ≤ |x|) : u < -(2*e) ↔ x < 0 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  constructor
  · intro h; linarith
  · intro h
    have hs := hx h.ne
    rw [abs_of_neg h] at hs
    linarith

def approxNegative (q : ℕ[X]) (w : Word) : Bool :=
  match readAlg w with
  | none => false
  | some (b,ts) =>
    let k := q.eval w.length
    checks ts && decide (estimate b ts (precisionFor w.length k) < -(1 / 2^(k+1)))

theorem approxNegative_spec {q : ℕ[X]} (hq : Separated q) (w : Word) :
    approxNegative q w = true ↔ algsum w := by
  cases hw : readAlg w with
  | none => simp [approxNegative,algsum,hw]
  | some p =>
    obtain ⟨b,ts⟩ := p
    simp only [approxNegative,algsum,hw,Option.some.injEq,exists_eq_left',
      Bool.and_eq_true,decide_eq_true_eq,checks_iff b]
    by_cases h : ∃ x, (algInput b ts).hasValue x
    · rw [and_iff_right h]
      obtain ⟨x,hx⟩ := h
      rw [AlgSum.accepts_iff hx]
      let k := q.eval w.length
      have he : 1 / (2:ℝ)^(k+1) = 2 * (1 / 2^(k+2)) := by
        rw [pow_succ _ (k+1)]
        field_simp
      rw [← Rat.cast_lt (K := ℝ)]
      push_cast
      rw [he]
      refine compare_gap (by positivity) (estimate_error hw hx k) (fun hn => ?_)
      refine le_trans ?_ (hq w b ts x hw hx hn)
      change 4 * (1 / (2:ℝ)^(k+2)) ≤ 1 / 2^k
      rw [pow_add]
      field_simp
      norm_num
    · exact iff_of_false (fun hh => h hh.1) (fun ⟨x,_,hx⟩ => h ⟨x,hx⟩)

theorem conditional_gas {q : ℕ[X]} (hq : Separated q) (w : Word) :
    approxNegative q (gasToAlg w) = true ↔ hgas w :=
  (approxNegative_spec hq _).trans (gasToAlg_spec _).symm

theorem conditional_hls {q : ℕ[X]} (hq : Separated q) (w : Word) :
    approxNegative q (hlsToAlg w) = true ↔ hls w :=
  (approxNegative_spec hq _).trans (hlsToAlg_spec _).symm


private theorem sum_size {ys : List Summand} (m : ℕ)
    (hy : ∀ t ∈ ys, SummandBound L t) :
    Sized (1 + ys.length * (L + approxBits L m + 1))
      (ys.map (fun t => t.1 * approx t m)).sum := by
  induction ys with
  | nil => simpa using Sized.zero
  | cons t ys ih =>
    have h := hy t List.mem_cons_self
    have ht := h.weight.mul (approx_size (s := t) h.left h.right m)
    have hs := ih (fun x hx => hy x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (ht.add hs).mono (by omega)

theorem estimate_size (hw : readAlg w = some (b,ts)) (m : ℕ) :
    Sized (w.length + (1 + w.length * (w.length + approxBits w.length m + 1)) + 1)
      (estimate b ts m) := by
  obtain ⟨hb,hl,ht⟩ := readAlg_bound hw
  exact (hb.add (sum_size m ht)).mono (by gcongr)

/-- Failure of the separation hypothesis is precisely the existence
of arbitrarily small nonzero values relative to every polynomial. -/
theorem not_separated :
    (¬ ∃ q, Separated q) ↔ ∀ q : ℕ[X],
      ∃ (w : Word) (b : ℚ) (ts : List Summand) (x : ℝ),
        readAlg w = some (b,ts) ∧ (algInput b ts).hasValue x ∧
        0 < |x| ∧ |x| < 1 / (2:ℝ)^(q.eval w.length) := by
  simp only [Separated,not_exists,not_forall,exists_prop,not_le,abs_pos]

end PlanarHgas.BitWords
