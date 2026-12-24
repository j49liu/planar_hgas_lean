import PlanarHgas.CHResidues

/-! A sign test using only short residue sums. Scale the output by
successive powers of two. Before the first score away from either end
of the interval, the absolute scaled output stays below a quarter of
the modulus. At that first score the nearer endpoint determines the sign.
The test for an earlier score quantifies over the index in parallel. -/

namespace PlanarHgas.CHR

open Slp

private theorem interval {U T X k : ℤ} (hu : 0 < U) (ht : 0 ≤ T) (ht' : T < 32*U)
    (hl : T ≤ X + k*(32*U)) (hh : X + k*(32*U) ≤ T+U)
    (hx : -8*U ≤ X) (hy : X ≤ 8*U) :
    ((X ≤ -4*U ∨ 4*U ≤ X) → 2*U ≤ T ∧ T ≤ 30*U) ∧
    (2*U ≤ T → T ≤ 30*U → (0 < X ↔ T < 16*U)) := by
  have hk : k = 0 ∨ k = 1 := by
    by_contra! hn
    rcases (show k ≤ -1 ∨ 2 ≤ k by omega) with hk|hk
    · linarith [mul_le_mul_of_nonneg_right hk hu.le]
    · linarith [mul_le_mul_of_nonneg_right hk hu.le]
  rcases hk with rfl|rfl <;> omega

def away (N : ℕ) (x : ℤ) := 2*N ≤ score N x ∧ score N x ≤ 30*N

theorem away_spec {N : ℕ} (hn : 0 < N) {x : ℤ} (hx : 4*x.natAbs ≤ primorial N) :
    (primorial N ≤ 8*x.natAbs → away N x) ∧
      (away N x → (0 < x ↔ score N x < 16*N)) := by
  let M : ℤ := primorial N
  let U : ℤ := N*M
  let T : ℤ := score N x*M
  let X : ℤ := 32*N*x
  have hm : 0 < M := by unfold M; exact_mod_cast primorial_pos N
  have hN : 0 < (N : ℤ) := by omega
  have hu : 0 < U := mul_pos hN hm
  have ht : 0 ≤ T := mul_nonneg (Int.natCast_nonneg _) hm.le
  have hs : score N x < 32*N := Nat.mod_lt _ (by omega)
  have hcmp (c : ℤ) : c * U = (c*N)*M := (mul_assoc _ _ _).symm
  have ht' : T < 32*U := by
    rw [hcmp]
    exact mul_lt_mul_of_pos_right (by omega) hm
  obtain ⟨k,hl,hh⟩ := score_spec N x
  have hz : -M ≤ 4*x ∧ 4*x ≤ M := by unfold M; omega
  have h₁ : -8*U ≤ X := by
    unfold X U
    linarith [mul_le_mul_of_nonneg_left hz.1 hN.le]
  have h₂ : X ≤ 8*U := by
    unfold X U
    linarith [mul_le_mul_of_nonneg_left hz.2 hN.le]
  have h := interval hu ht ht' hl hh h₁ h₂
  have he : away N x ↔ 2*U ≤ T ∧ T ≤ 30*U := by
    rw [hcmp,hcmp 30]
    unfold T away
    rw [mul_le_mul_iff_left₀ hm,mul_le_mul_iff_left₀ hm]
    omega
  rw [he]
  constructor
  · intro hv
    apply h.1
    rcases (show 8*x ≤ -M ∨ M ≤ 8*x by unfold M; omega) with h|h
    · left
      unfold U
      linarith [mul_le_mul_of_nonneg_left h hN.le]
    · right
      unfold U
      linarith [mul_le_mul_of_nonneg_left h hN.le]
  · rintro ⟨ha,hb⟩
    have h₃ := h.2 ha hb
    rw [hcmp 16] at h₃
    unfold T at h₃
    rw [mul_pos_iff_of_pos_left (by omega : 0 < 32*(N : ℤ)),
      mul_lt_mul_iff_left₀ hm] at h₃
    omega

def scaled (x : ℤ) (j : ℕ) := x * 2^j

def firstTest (N : ℕ) (x : ℤ) : Prop :=
  ∃ j ≤ 2*N, away N (scaled x j) ∧ score N (scaled x j) < 16*N ∧
    ∀ i < j, ¬ away N (scaled x i)

private theorem before {N : ℕ} (hn : 0 < N) {x : ℤ} (hx : 8*x.natAbs ≤ primorial N)
    (j : ℕ) (he : ∀ i < j, ¬ away N (scaled x i)) :
    4*(scaled x j).natAbs ≤ primorial N := by
  induction j with
  | zero => simp [scaled]; omega
  | succ j ih =>
    have hh := (away_spec hn (ih (fun i hi => he _ (by omega)))).1
    have hl := lt_of_not_ge (mt hh (he j (by omega)))
    rw [scaled,pow_succ,← mul_assoc,Int.natAbs_mul]
    change 4*((scaled x j).natAbs * 2) ≤ _
    omega

theorem firstTest_spec {N : ℕ} (hn : 0 < N) {x : ℤ} (hx : 8*x.natAbs ≤ primorial N) :
    firstTest N x ↔ 0 < x := by
  classical
  constructor
  · rintro ⟨j,_,ha,hb,hc⟩
    have hp := ((away_spec hn (before hn hx j hc)).2 ha).mpr hb
    exact (mul_pos_iff_of_pos_right (by positivity : (0:ℤ) < 2^j)).mp hp
  · intro hp
    have he : ∃ j, j ≤ 2*N ∧ away N (scaled x j) := by
      by_contra! h
      have hb := before hn hx (2*N) (fun i hi => h i hi.le)
      have hu := (away_spec hn hb).1
      apply h (2*N) le_rfl
      apply hu
      have hl := modulus_bits N
      have hpos : 0 < x.natAbs := by omega
      rw [scaled,Int.natAbs_mul,Int.natAbs_pow]
      change primorial N ≤ 8*(x.natAbs * 2^(2*N))
      exact hl.trans ((Nat.le_mul_of_pos_left _ hpos).trans (Nat.le_mul_of_pos_left _ (by decide)))
    obtain ⟨hl,ha⟩ := Nat.find_spec he
    have hc (i) (hi : i < Nat.find he) : ¬ away N (scaled x i) :=
      fun h => Nat.find_min he hi ⟨by omega,h⟩
    exact ⟨_,hl,ha,((away_spec hn (before hn hx _ hc)).2 ha).mp
      (mul_pos hp (by positivity)),hc⟩

theorem firstTest_program {n : ℕ} (p : Program n) :
    firstTest (cutoff n) p.output ↔ p.positive :=
  firstTest_spec (cutoff_pos n) (output_bound p)

end PlanarHgas.CHR
