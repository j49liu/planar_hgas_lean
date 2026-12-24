import PlanarHgas.DenseRemainder
import PlanarHgas.DenseDiv
import PlanarHgas.SturmAlgorithm

/-!
# The dense gcd and Sturm division trace

The same list of pairs describes the divisions used for the gcd and the
Sturm sign query. Each pair is a remainder-chain state. The degree of
the initial divisor bounds the number of divisions.
-/

namespace PlanarHgas.DenseRat

open Polynomial Subdivision

variable {a b p q : List ℚ} {j n τ : ℕ}

/-- Record exactly the pairs at which the algorithm performs a division. -/
def divisions : ℕ → List ℚ → List ℚ → List (List ℚ × List ℚ)
  | 0, _, _ => []
  | j+1, a, b =>
    if lc b = 0 then [] else (a,b) :: divisions j b (rem a b)

theorem divisions_length (j : ℕ) (a b : List ℚ) :
    (divisions j a b).length ≤ j := by
  induction j generalizing a b with
  | zero => simp [divisions]
  | succ j ih =>
    rw [divisions]
    split
    · simp
    · exact Nat.succ_le_succ (ih _ _)

theorem divisions_mem (h : (p,q) ∈ divisions j a b) :
    ∃ i < j, RemChain a b i p q := by
  suffices ∀ {u v : List ℚ} {k : ℕ}, RemChain a b k u v →
      (p,q) ∈ divisions j u v → ∃ i < k+j, RemChain a b i p q by
    simpa using this (k := 0) RemChain.start h
  clear h
  induction j with
  | zero => simp [divisions]
  | succ j ih =>
    intro u v k hc hm
    rw [divisions] at hm
    split at hm
    · simp at hm
    · rename_i hv
      rcases List.mem_cons.mp hm with he | he
      · cases he
        exact ⟨k, by omega, hc⟩
      · obtain ⟨i, hi, hr⟩ := ih (hc.step hv (Or.inl rfl)) he
        exact ⟨i, by omega, hr⟩

theorem divisions_bits (h : (p,q) ∈ divisions j a b) (ha : a.length ≤ n) (hb : b.length ≤ n)
    (ca : ∀ y ∈ a, Sized τ y) (cb : ∀ y ∈ b, Sized τ y) :
    p.length ≤ n ∧ q.length ≤ n ∧
      (∀ y ∈ p, Sized (remBits n τ) y) ∧ (∀ y ∈ q, Sized (remBits n τ) y) := by
  obtain ⟨_,_,hc⟩ := divisions_mem h
  obtain ⟨hp,hq⟩ := hc.length_le ha hb
  exact ⟨hp,hq,hc.bits ha hb ca cb⟩

theorem run_eq_divisions (j : ℕ) (a b : List ℚ) :
    Sturm.run j a b = (divisions j a b).foldr (fun w s => Sturm.ends w.1 w.2 - s) 0 := by
  induction j generalizing a b with
  | zero => rfl
  | succ j ih =>
    rw [Sturm.run, divisions]
    split <;> simp [ih]

private theorem terminal_chain {p q : List ℚ} {j : ℕ} (h : RemChain a b j p q)
    (he : EuclideanDomain.gcd (poly q) (poly p) = poly (gcd b a)) :
    ∃ i r s, RemChain a b i r s ∧ poly r = poly (gcd b a) := by
  by_cases hz : lc q = 0
  · rw [(lc_eq_zero_iff q).mp hz, EuclideanDomain.gcd_zero_left] at he
    exact ⟨j,p,q,h,he⟩
  have hq := (lc_ne_zero_iff q).mp hz
  have hnext : EuclideanDomain.gcd (poly (rem p q)) (poly q) = poly (gcd b a) := by
    rw [poly_rem]
    exact (EuclideanDomain.gcd_val _ _).symm.trans he
  exact terminal_chain (h.step hz (Or.inl rfl)) hnext
termination_by (poly q).degree
decreasing_by rw [poly_rem]; exact degree_mod_lt _ hq

/-- Coefficient bound for the unnormalized gcd returned by dense division. -/
theorem gcd_bits (ha : a.length ≤ n) (hb : b.length ≤ n)
    (ca : ∀ y ∈ a, Sized τ y) (cb : ∀ y ∈ b, Sized τ y) :
    ∀ y ∈ gcd a b, Sized (remBits n τ) y := by
  obtain ⟨j,r,s,hc,he⟩ := terminal_chain (a := b) (b := a) RemChain.start (poly_gcd a b).symm
  have hr := (hc.bits hb ha cb ca).1
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
  have heq := congrArg (fun p : ℝ[X] => p.coeff i) he
  simp only [coeff_poly, List.getElem?_eq_getElem hi, Option.getD_some, Rat.cast_inj] at heq
  rw [← heq]
  by_cases ht : i < r.length
  · rw [List.getElem?_eq_getElem ht, Option.getD_some]
    exact hr _ (List.getElem_mem ht)
  · rw [List.getElem?_eq_none (not_lt.mp ht)]
    exact Sized.zero.mono (by dsimp only [remBits]; omega)

end PlanarHgas.DenseRat
