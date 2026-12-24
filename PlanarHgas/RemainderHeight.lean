import PlanarHgas.RemainderSystem

/-!
# Polynomial bit bounds for the actual Euclidean remainders

The cofactor normalization used in the coefficient system does not change
the algorithm. In the next step the new cofactor has leading coefficient
`± lc(P) / (lc(Q) / lc(T))`. Thus a step costs only one further copy of
the normalized bit bound. This covers both ordinary and signed remainders,
without restrictions on degree gaps or the final gcd.
-/

namespace PlanarHgas.Remainder

open Polynomial Subdivision

variable {A B P Q R : ℚ[X]} {a b : ℤ[X]} {n τ j : ℕ}
local notation "ℚ₀" => algebraMap ℤ ℚ

/-- Consecutive entries at step `j`. Either sign may be used at any step. -/
inductive Chain (A B : ℚ[X]) : ℕ → ℚ[X] → ℚ[X] → Prop
  | start : Chain A B 0 A B
  | step {j : ℕ} {P Q R : ℚ[X]} (h : Chain A B j P Q) (hq : Q ≠ 0)
      (hr : R = P % Q ∨ R = -(P % Q)) : Chain A B (j+1) Q R

theorem Chain.length_bound (h : Chain A B j P Q) (hb : B.natDegree ≤ n) :
    j ≤ n+1 ∧ (Q ≠ 0 → Q.natDegree + j ≤ n) := by
  induction h with
  | start => simp [hb]
  | @step i P Q R ht hq hr ih =>
    have he := ih.2 hq
    refine ⟨by omega, fun hn => ?_⟩
    have hlt : R.degree < Q.degree := by
      rcases hr with rfl | rfl
      · exact degree_mod_lt _ hq
      · rw [degree_neg]; exact degree_mod_lt _ hq
    have := natDegree_lt_natDegree hn hlt
    omega

theorem Chain.shift_first (h : Chain A B j P Q) :
    (P = A ∧ Q = B) ∨
      ∃ i Z, B ≠ 0 ∧ (Z = A % B ∨ Z = -(A % B)) ∧ Chain B Z i P Q := by
  induction h with
  | start => exact Or.inl ⟨rfl,rfl⟩
  | @step i P Q R ht hq hr ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨k,Z,hB,hZ,hc⟩
    · exact ⟨0,R,hq,hr,.start⟩
    · exact ⟨k+1,Z,hB,hZ,hc.step hq hr⟩

def stageBits (n τ j : ℕ) := τ+1 + j*(minorHeight n τ + 1)

def chainBits (n τ : ℕ) := stageBits n τ (n+2)

theorem stageBits_succ : stageBits n τ (j+1) = stageBits n τ j + (minorHeight n τ + 1) := by
  unfold stageBits
  rw [Nat.succ_mul, ← Nat.add_assoc]

theorem stageBits_mono {i : ℕ} (h : i ≤ j) : stageBits n τ i ≤ stageBits n τ j := by
  unfold stageBits
  gcongr

private theorem int_sized (ha : ∀ i, |a.coeff i| ≤ (2:ℤ)^τ) (i : ℕ) :
    Sized (τ+1) ((a.map ℚ₀).coeff i) := by
  rw [coeff_map]
  change Sized (τ+1) (a.coeff i : ℚ)
  simp [Sized, int_size (ha i)]

/-- Bounds for the previous remainder and the current cofactor propagate
together. This simultaneous induction avoids multiplying the previous bit
budget by the degree of the divisor. -/
private theorem bounded_frame (h : Chain (a.map ℚ₀) (b.map ℚ₀) j P Q)
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (ca : ∀ i, |a.coeff i| ≤ (2:ℤ)^τ) (cb : ∀ i, |b.coeff i| ≤ (2:ℤ)^τ)
    (hne : a.map ℚ₀ ≠ 0) (hle : (b.map ℚ₀).degree ≤ (a.map ℚ₀).degree) :
    ∃ U T, Frame (a.map ℚ₀) (b.map ℚ₀) P Q U T ∧
      (∀ i, Sized (stageBits n τ j) (P.coeff i)) ∧
      Sized (stageBits n τ j) T.leadingCoeff := by
  induction h with
  | start =>
    refine ⟨0,1,initial hne hle, ?_, ?_⟩
    · simpa [stageBits] using int_sized ca
    · rw [leadingCoeff_one]
      exact Sized.one.mono (by unfold stageBits; omega)
  | @step j P Q R prev hq hr ih =>
    obtain ⟨U,T,hf,hp,ht⟩ := ih
    have hnorm := normalized_bits hf ha hb ca cb
    have hcoeff (i : ℕ) : Sized (stageBits n τ (j+1)) (Q.coeff i) := by
      have he := ht.mul (hnorm i)
      rwa [mul_div_cancel₀ _ (leadingCoeff_ne_zero.mpr hf.pivot), ← stageBits_succ] at he
    have hscale : Sized (stageBits n τ (j+1)) (U-(P/Q)*T).leadingCoeff := by
      rw [hf.next_pivot_lc hq, stageBits_succ]
      exact ((hp P.natDegree).div (hnorm Q.natDegree)).neg
    rcases hr with rfl | rfl
    · exact ⟨_,_,hf.next hq, hcoeff,hscale⟩
    · exact ⟨_,_,(hf.next hq).neg_right (degree_mod_lt _ hq),hcoeff,
        by rw [leadingCoeff_neg]; exact hscale.neg⟩

def Height (k : ℕ) (P : ℚ[X]) : Prop := ∀ i, Sized k (P.coeff i)

private theorem sorted_bits (h : Chain (a.map ℚ₀) (b.map ℚ₀) j P Q)
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (ca : ∀ i, |a.coeff i| ≤ (2:ℤ)^τ) (cb : ∀ i, |b.coeff i| ≤ (2:ℤ)^τ)
    (hne : a.map ℚ₀ ≠ 0) (hle : (b.map ℚ₀).degree ≤ (a.map ℚ₀).degree) :
    Height (chainBits n τ) P ∧ Height (chainBits n τ) Q := by
  obtain ⟨U,T,hf,hp,ht⟩ := bounded_frame h ha hb ca cb hne hle
  have hu := (h.length_bound (natDegree_map_le.trans hb)).1
  refine ⟨fun i => (hp i).mono (stageBits_mono (by omega)), ?_⟩
  intro i
  have he := ht.mul (normalized_bits hf ha hb ca cb i)
  rw [mul_div_cancel₀ _ (leadingCoeff_ne_zero.mpr hf.pivot), ← stageBits_succ] at he
  exact he.mono (stageBits_mono (by omega))

/-- Every pair reached by ordinary or signed polynomial division from two
integer polynomials has a polynomial bound on the reduced numerator and
denominator sizes. The initial order of the inputs is arbitrary. -/
theorem Chain.integer_bits (h : Chain (a.map ℚ₀) (b.map ℚ₀) j P Q)
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (ca : ∀ i, |a.coeff i| ≤ (2:ℤ)^τ) (cb : ∀ i, |b.coeff i| ≤ (2:ℤ)^τ) :
    Height (chainBits n τ) P ∧ Height (chainBits n τ) Q := by
  rcases h.shift_first with ⟨rfl,rfl⟩ | ⟨k,Z,hb',hZ,hk⟩
  · have ht : τ+1 ≤ chainBits n τ := Nat.le_add_right _ _
    exact ⟨fun i => (int_sized ca i).mono ht, fun i => (int_sized cb i).mono ht⟩
  rcases le_or_gt (b.map ℚ₀).degree (a.map ℚ₀).degree with hle | hlt
  · have ha' : a.map ℚ₀ ≠ 0 := by
      intro hz
      rw [hz, degree_zero] at hle
      exact hb' (degree_eq_bot.mp (le_bot_iff.mp hle))
    exact sorted_bits h ha hb ca cb ha' hle
  rw [(mod_eq_self_iff hb').mpr hlt] at hZ
  rcases hZ with rfl | rfl
  · exact sorted_bits hk hb ha cb ca hb' hlt.le
  · rw [← Polynomial.map_neg] at hk
    exact sorted_bits hk hb (by simpa using ha) cb (by simpa using ca)
      hb' (by simpa using hlt.le)

end PlanarHgas.Remainder
