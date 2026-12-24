import PlanarHgas.AlgHeight

/-! Polynomial bounds for every dense arithmetic step in the Möbius kernel.
The same bound controls the two inputs to each complex multiplication. -/

namespace PlanarHgas.DenseRat.Height

variable {d k l n : ℕ} {x y : ℚ} {p q : Fraction}

theorem small_one (k : ℕ) : Small k 1 :=
  ⟨by rw [abs_one]; exact one_le_pow₀ (by norm_num),
    by rw [Rat.den_one]; exact Nat.one_le_pow _ _ (by decide)⟩

theorem Bound.single (hx : Small k x) (hd : x.den ∣ d) : Bound d (k + 1) [x] :=
  ⟨by simp, by simpa [mass] using (hx.mono (Nat.le_succ k)).norm, by simpa [Clears]⟩

theorem const_bound (hx : Small k x) : PairBound (k + 1) (Mobius.const x) :=
  ⟨x.den, x.den_pos, (hx.mono (Nat.le_succ k)).den, Bound.single hx dvd_rfl, Bound.nil _ _⟩

theorem offset_bound (hx : Small k x) : PairBound (k + 3) (offsetFraction x) := by
  refine ⟨x.den, x.den_pos, (hx.mono (Nat.le_add_right k 3)).den,
    (Bound.single hx dvd_rfl).mono dvd_rfl (by omega), ?_⟩
  exact (show Bound x.den 3 [1,0,1] from
    ⟨le_rfl, by norm_num [mass], by simp [Clears]⟩).mono dvd_rfl (by omega)

theorem linear_bound (hx : Small k x) (hy : Small k y) :
    PairBound (k + k + 2) (Mobius.linear x y) := by
  refine ⟨x.den * y.den, Nat.mul_pos x.den_pos y.den_pos,
    (pair_den hx.den hy.den).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)), ?_,
    (Bound.single hy dvd_rfl).mono (dvd_mul_left _ _) (by omega)⟩
  refine ⟨by simp [Mobius.linear], ?_, ?_⟩
  · simpa [Mobius.linear, mass] using (hx.mono (show k ≤ k + k + 2 by omega)).norm
  · simp [Mobius.linear, Clears]

theorem PairBound.power (hp : PairBound k p) (n : ℕ) :
    PairBound ((k + 1) * n + 1) (Mobius.power p n) := by
  induction n with
  | zero => simpa [Mobius.power] using const_bound (small_one 0)
  | succ n ih =>
    rw [Mobius.power, Nat.mul_succ]
    exact (ih.times hp).mono (by omega)

theorem sumTo_bound (f : ℕ → Fraction) (n : ℕ) (h : ∀ i < n, PairBound k (f i)) :
    PairBound ((k + 1) * n) (Mobius.sumTo f n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, Mobius.sumTo]
    exact ⟨1, by decide, by decide, Bound.nil _ _, Bound.nil _ _⟩
  | succ n ih =>
    rw [Mobius.sumTo, Nat.mul_succ]
    exact ((ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).plus (h n (Nat.lt_succ_self _))).mono
      (by omega)

def pullCost (n k : ℕ) :=
  let t := (k + k + 2 + 1) * n + 1
  (k + 1 + t + 1 + t + 1 + 1) * (n + 1)

theorem pull_bound (a : List ℚ) (ha : ∀ i ≤ n, Small k (a[i]?.getD 0))
    (hp : PairBound (k + k + 2) p) (hq : PairBound (k + k + 2) q) :
    PairBound (pullCost n k) (Mobius.pull a n p q) := by
  apply sumTo_bound
  intro i hi
  have hi' := Nat.le_of_lt_succ hi
  have h1 := (hp.power i).mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi') 1)
  have h2 := (hq.power (n - i)).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le n i)) 1)
  exact ((const_bound (ha i hi')).times h1).times h2

private theorem dot_bound (hp : PairBound k p) (hq : PairBound l q) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2 ^ (k+l+1) ∧ Bound d (k+l+1) (Mobius.dot p q) := by
  obtain ⟨d, hd, hd', ha, hb⟩ := hp
  obtain ⟨e, he, he', hc, hf⟩ := hq
  exact ⟨d * e, Nat.mul_pos hd he, pair_den hd' he', (ha.mul hc).add (hb.mul hf)⟩

theorem quotient_bound (hp : PairBound k p) (hq : PairBound l q) :
    PairBound (k + l + 1 + (l + l + 1) + 1) (Mobius.dot p q, Mobius.dot q q) := by
  obtain ⟨d, hd, hd', ha⟩ := dot_bound hp hq
  obtain ⟨e, he, he', hb⟩ := dot_bound hq hq
  exact ⟨d * e, Nat.mul_pos hd he, pair_den hd' he',
    ha.mono (dvd_mul_right _ _) (by omega), hb.mono (dvd_mul_left _ _) (by omega)⟩

def kernelCost (n k : ℕ) :=
  let N := pullCost n k
  let M := N + ((k + k + 2 + 1) * 2 + 1) + 1
  N + M + 1 + (M + M + 1) + 1

theorem kernelCost_mono {n' k' : ℕ} (hn : n ≤ n') (hk : k ≤ k') :
    kernelCost n k ≤ kernelCost n' k' := by
  unfold kernelCost pullCost
  dsimp only
  gcongr

theorem kernel_bound (a : List ℚ)
    (ha : ∀ i ≤ deg a, Small k (a[i]?.getD 0))
    (hb : ∀ i ≤ deg a, Small k ((0 :: deriv a)[i]?.getD 0))
    (hx : Small k x) (hy : Small k y) :
    PairBound (kernelCost (deg a) k) (Mobius.kernel a x y) := by
  have hp := linear_bound hy hx
  have hq := linear_bound (small_one k) (small_one k)
  exact quotient_bound (pull_bound _ hb hp hq)
    ((pull_bound _ ha hp hq).times (hq.power 2))

def rootCost (n k : ℕ) := k + k + 1 + 1 + kernelCost n k

theorem rootCost_mono {n' k' : ℕ} (hn : n ≤ n') (hk : k ≤ k') :
    rootCost n k ≤ rootCost n' k' :=
  Nat.add_le_add (by omega) (kernelCost_mono hn hk)

theorem root_bound (a : List ℤ)
    (ha : ∀ i ≤ deg (diskPoly a), Small k ((diskPoly a)[i]?.getD 0))
    (hb : ∀ i ≤ deg (diskPoly a), Small k ((0 :: deriv (diskPoly a))[i]?.getD 0))
    (hx : Small k x) (hy : Small k y) :
    PairBound (rootCost (deg (diskPoly a)) k) (rootFraction a x y) := by
  have hhalf : Small 1 ((2 : ℚ)⁻¹) := ⟨by norm_num, by norm_num [Rat.den_inv]⟩
  rw [rootFraction, div_eq_mul_inv]
  exact (kernel_bound _ ha hb hx hy).weighted ((hy.sub hx).mul hhalf)

end PlanarHgas.DenseRat.Height
