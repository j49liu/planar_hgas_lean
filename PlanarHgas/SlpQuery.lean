import PlanarHgas.Slp

/-! Actual gate sequences for both integer sign queries in Section 6. -/

namespace PlanarHgas.Slp
namespace Program
variable {n : ℕ}

/-- Each squaring reads the previous register twice. -/
def squares (p : Program n) : (q : ℕ) → Program (n + q)
  | 0 => p
  | q + 1 =>
    let a := p.squares q
    a.step .mul (Fin.last _) (Fin.last _)

theorem squares_old (p : Program n) (i : Fin (n + 1)) (q : ℕ) :
    (p.squares q).val (keep i q) = p.val i := by
  induction q with
  | zero => rfl
  | succ q ih => rw [squares, keep_succ, val_old, ih]

theorem squares_output (p : Program n) (q : ℕ) :
    (p.squares q).output = p.output ^ (2 ^ q : ℕ) := by
  unfold output
  induction q with
  | zero => simp [squares]
  | succ q ih =>
    rw [squares]
    refine (val_new _ _ _ _).trans ?_
    rw [Op.apply, ih, pow_succ, pow_mul, sq]

/-- Form σ · 2^(2^q + 1) from register zero, without using an integer
literal other than the initial 1. -/
def threshold (p : Program n) (q : ℕ) (σ : ℤ) : Program (n + 1 + q + 3) :=
  let a := (p.step .add 0 0).squares q
  (a.step .add (Fin.last _) (Fin.last _)).orient σ

def acrossThreshold (i : Fin (n + 1)) (q : ℕ) : Fin (n + 1 + q + 3 + 1) :=
  (keep i.castSucc q).castSucc.castSucc.castSucc

theorem threshold_old (p : Program n) (i : Fin (n + 1)) (q : ℕ) (σ : ℤ) :
    (p.threshold q σ).val (acrossThreshold i q) = p.val i := by
  rw [threshold, acrossThreshold, orient_old, val_old, squares_old, val_old]

theorem threshold_output (p : Program n) (q : ℕ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    (p.threshold q σ).output = σ * 2 ^ (2 ^ q + 1 : ℕ) := by
  rw [threshold, orient_output _ hσ]
  have h := squares_output (p.step .add 0 0) q
  unfold output at h ⊢
  rw [val_new, Op.apply, h, val_new, Op.apply, val_zero, pow_succ]
  ring

/-- Given numerator and denominator registers, append the threshold,
then three gates for (σ E N − M) M. -/
def query (p : Program n) (i j : Fin (n + 1)) (q : ℕ) (σ : ℤ) : Program (n + 1 + q + 6) :=
  let a := (p.threshold q σ).step .mul (Fin.last _) (acrossThreshold i q)
  let b := a.step .sub (Fin.last _) (acrossThreshold j q).castSucc
  b.step .mul (Fin.last _) (acrossThreshold j q).castSucc.castSucc

theorem query_gates (p : Program n) (i j : Fin (n + 1)) (q : ℕ) (σ : ℤ) :
    (p.query i j q σ).gates = p.gates + q + 7 := by unfold gates; omega

theorem query_output (p : Program n) (i j : Fin (n + 1)) (q : ℕ) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) : (p.query i j q σ).output =
      σ * 2 ^ (2 ^ q + 1 : ℕ) * p.val i * p.val j - p.val j ^ 2 := by
  have h := threshold_output p q hσ
  unfold output at h ⊢
  simp only [query, val_new, val_old, threshold_old, Op.apply, h]
  ring

theorem intsign_output (p : Program n) (i j : Fin (n + 1)) (q : ℕ) :
    (p.query i j q (-1)).output =
      -(2 : ℤ) ^ (2 ^ q + 1 : ℕ) * p.val i * p.val j - p.val j ^ 2 := by
  rw [query_output _ _ _ _ (Or.inr rfl), neg_one_mul]

/-- Correctness of the generated PosSLP instance under the error and
separation estimates, for either orientation and either denominator sign. -/
theorem query_positive (p : Program n) (i j : Fin (n + 1)) {q : ℕ} {s : ℝ} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hM : p.val j ≠ 0)
    (hsep : s = 0 ∨ 1 / (2 : ℝ) ^ (2 ^ q : ℕ) ≤ |s|)
    (herr : |(p.val i : ℝ) / p.val j - s| ≤ 1 / (2 : ℝ) ^ (2 ^ q + 2 : ℕ)) :
    0 < (σ : ℝ) * s ↔ (p.query i j q σ).positive := by
  rw [positive, query_output _ _ _ _ hσ]
  exact posSLP_sign_query hσ hM hsep herr

theorem intsign_positive (p : Program n) (i j : Fin (n + 1)) {q : ℕ} {s : ℝ}
    (hM : p.val j ≠ 0) (hsep : s = 0 ∨ 1 / (2 : ℝ) ^ (2 ^ q : ℕ) ≤ |s|)
    (herr : |(p.val i : ℝ) / p.val j - s| ≤ 1 / (2 : ℝ) ^ (2 ^ q + 2 : ℕ)) :
    s < 0 ↔ (p.query i j q (-1)).positive := by
  rw [positive, intsign_output]
  exact intsign_query hM hsep herr

end Program

end PlanarHgas.Slp
