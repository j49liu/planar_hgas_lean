import PlanarHgas.QuasiSlots
import PlanarHgas.Dense
import PlanarHgas.DenseRat

/-!
# Sparse weighted forms and the four quadrant charts

On a chart `x = s`, `y = t*r` with fixed signs and `r ≥ 0`, put
`r^p = u²`. Dividing out the common power of `r` gives an ordinary
polynomial in `u`. Only the quotient of a y exponent by p enters its
degree. The input exponents themselves remain binary integers.
-/

namespace PlanarHgas.Quasi.Input

open Polynomial DenseRat

structure Term where
  c : ℚ
  i : ℕ
  j : ℕ
deriving Repr

abbrev Form := List Term

def terms (p q k d : ℕ) (a : Fin (d+1) → ℚ) : Form :=
  List.ofFn fun i => ⟨a i, offset p q k + q*(d-i.val), offset q p k + p*i.val⟩

/-- The external order is increasing in the x exponent. The internal order
matches the ascending y indices of the homogeneous dense encoding. -/
def fromList (p q k : ℕ) (a : List ℚ) : Form :=
  match a.length with
  | 0 => []
  | d+1 => terms p q k d (fun i => a.reverse[i.val]?.getD 0)

def Correct (p q k : ℕ) (f : Form) : Prop := ∀ t ∈ f, p*t.i + q*t.j = k

noncomputable def value (f : Form) (x y : ℝ) : ℝ :=
  (f.map (fun t => (t.c:ℝ)*x^t.i*y^t.j)).sum

/-- Axis and quadrant evaluations need only the parity or vanishing
of an exponent. These branches avoid iterating to a binary exponent. -/
def signPow (s : ℚ) (n : ℕ) : ℚ :=
  if s = 1 then 1 else if s = -1 then (if Even n then 1 else -1)
  else if s = 0 then (if n = 0 then 1 else 0) else s^n

theorem signPow_eq (s : ℚ) (n : ℕ) : signPow s n = s^n := by
  unfold signPow
  split
  · simp_all
  split
  · subst s
    split
    · rename_i he
      exact (he.neg_one_pow).symm
    · rename_i ho
      exact (Nat.not_even_iff_odd.mp ho).neg_one_pow.symm
  split
  · subst s
    split
    · simp_all
    · rename_i hn
      rw [zero_pow hn]
  · rfl

def atPoint (f : Form) (x y : ℚ) : ℚ :=
  (f.map (fun t => t.c * signPow x t.i * signPow y t.j)).sum

theorem atPoint_eq (f : Form) (x y : ℚ) : (atPoint f x y : ℝ) = value f x y := by
  induction f with
  | nil => simp [atPoint,value]
  | cons t f ih =>
    simp only [atPoint,signPow_eq,value,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_pow] at *
    rw [ih]

variable {p q k d δ : ℕ} {f g : Form} {a : List ℚ}

theorem fromList_correct (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hs : a.length = slots p q k) : Correct p q k (fromList p q k a) := by
  unfold fromList
  cases he : a.length with
  | zero => simp [Correct]
  | succ d =>
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact position_weight hp hq hc (hs.symm.trans he) i

theorem Correct.weight (hf : Correct p q k f) : Weight p q ↑k (value f) := by
  induction f with
  | nil => simpa [value] using (Weight.zero (p := p) (q := q) (k := (k:ℤ)))
  | cons t f ih =>
    have h := hf t List.mem_cons_self
    exact (Weight.monomial (t.c:ℝ) t.i t.j (by rw [h])).add
      (ih (fun _ ht => hf _ (List.mem_cons_of_mem _ ht)))

theorem value_fromList {u v : ℕ} (hu : offset p q k = u) (hv : offset q p k = v)
    (ha : a.length = d+1) (x y : ℝ) :
    value (fromList p q k a) x y = x^u * y^v *
      dense d (fun i => (a.reverse[i.val]?.getD 0 : ℚ)) (x^q) (y^p) := by
  rw [fromList,ha]
  simp only [terms,value,List.map_ofFn,List.sum_ofFn,Function.comp_apply,hu,hv,dense]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add,pow_add,pow_mul,pow_mul]
  ring

def times (c : ℚ) (i j : ℕ) (f : Form) : Form :=
  f.map fun t => ⟨c*t.c,i+t.i,j+t.j⟩

theorem Correct.times (hf : Correct p q k f) (c : ℚ) (i j : ℕ) :
    Correct p q (p*i+q*j+k) (times c i j f) := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  dsimp only
  rw [← hf s hs]
  ring

theorem value_times (c : ℚ) (i j : ℕ) (f : Form) (x y : ℝ) :
    value (times c i j f) x y = c*x^i*y^j*value f x y := by
  induction f with
  | nil => simp [value,times]
  | cons t f ih =>
    simp only [times,value,List.map_cons,List.sum_cons,Rat.cast_mul] at *
    rw [ih, pow_add,pow_add]
    ring

def angularForm (p q : ℕ) (f g : Form) : Form :=
  times p 1 0 g ++ times (-q:ℚ) 0 1 f

def radialForm (p q : ℕ) (f g : Form) : Form :=
  times q (2*q-1) 0 f ++ times p 0 (2*p-1) g

theorem angularForm_eq (p q : ℕ) (f g : Form) :
    value (angularForm p q f g) = K p q (value f) (value g) := by
  funext x y
  rw [angularForm,show ∀ u v : Form, value (u ++ v) x y = value u x y + value v x y by
    simp [value], value_times,value_times]
  simp [K,sub_eq_add_neg]

theorem radialForm_eq (p q : ℕ) (f g : Form) :
    value (radialForm p q f g) = N p q (value f) (value g) := by
  funext x y
  rw [radialForm,show ∀ u v : Form, value (u ++ v) x y = value u x y + value v x y by
    simp [value], value_times,value_times]
  simp [N]

theorem angularForm_correct (hf : Correct p q (p+δ) f) (hg : Correct p q (q+δ) g) :
    Correct p q (p+q+δ) (angularForm p q f g) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact (hg.times _ _ _ t h).trans (by ring)
  · exact (hf.times _ _ _ t h).trans (by ring)

theorem radialForm_correct (hp : 0 < p) (hq : 0 < q)
    (hf : Correct p q (p+δ) f) (hg : Correct p q (q+δ) g) :
    Correct p q (2*p*q+δ) (radialForm p q f g) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · apply (hf.times _ _ _ t h).trans
    rw [mul_zero,add_zero,← add_assoc,← mul_add_one,Nat.sub_add_cancel (by omega)]
    ring
  · apply (hg.times _ _ _ t h).trans
    rw [mul_zero,zero_add,← add_assoc,← mul_add_one,Nat.sub_add_cancel (by omega)]
    ring

/-- Evaluate the x powers at s and the sign of the y powers at t.
The remaining variable u satisfies `u² = |y|^p`. -/
def chart (p : ℕ) (s t : ℚ) : Form → List ℚ
  | [] => []
  | m :: f => add (shift (2*(m.j/p)) [m.c * signPow s m.i * signPow t m.j]) (chart p s t f)

theorem chart_eq (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (hf : Correct p q k f)
    (s t : ℚ) {r u : ℝ} (hu : r^p = u^2) :
    value f s (t*r) = r^(offset q p k) * (poly (chart p s t f)).eval u := by
  obtain ⟨ha,hb,he⟩ := offset_spec hp hq hc k
  have hk : ((p*offset p q k + q*offset q p k : ℕ):ℤ) ≡ k [ZMOD ↑(p*q)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨residualDegree p q k, by omega⟩
  induction f with
  | nil => simp [chart,value]
  | cons m f ih =>
    have hm := hf m List.mem_cons_self
    obtain ⟨_,hj,_⟩ := exponents hp hq hc ha hb hk
      (show ((p*m.i + q*m.j : ℕ):ℤ) = k by rw [hm])
    have ht := ih (fun _ h => hf _ (List.mem_cons_of_mem _ h))
    have hv : r^m.j = r^(offset q p k)*(u^2)^(m.j/p) := by
      conv_lhs => rw [hj, pow_add, pow_mul, hu]
    rw [show value (m::f) s (t*r) = (m.c:ℝ)*(s:ℝ)^m.i*((t:ℝ)*r)^m.j + value f s (t*r)
      from rfl, ht, mul_pow, hv, chart, poly_add, poly_shift, poly_cons, poly_nil]
    simp only [signPow_eq,mul_zero,add_zero,eval_add,eval_mul,eval_pow,eval_X,eval_C,Rat.cast_mul,Rat.cast_pow]
    rw [pow_mul]
    ring

private theorem add_len (u v : List ℚ) : (add u v).length = max u.length v.length := by
  induction u generalizing v with
  | nil => simp [add]
  | cons x xs ih =>
    cases v with
    | nil => simp [add]
    | cons y ys => rw [add, List.length_cons, ih, List.length_cons, List.length_cons]; omega

theorem chart_length (hp : 0 < p) (hq : 0 < q) (hf : Correct p q k f) (s t : ℚ) :
    (chart p s t f).length ≤ 2*(k/(p*q))+1 := by
  induction f with
  | nil => simp [chart]
  | cons m f ih =>
    have hh : m.j/p ≤ k/(p*q) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [← mul_assoc, ← hf m List.mem_cons_self]
      exact (Nat.mul_le_mul_right q (Nat.div_mul_le_self _ _)).trans
        (by rw [mul_comm m.j]; exact Nat.le_add_left _ _)
    rw [chart, add_len]
    exact max_le (by simp [shift]; omega) (ih (fun _ h => hf _ (List.mem_cons_of_mem _ h)))

end PlanarHgas.Quasi.Input
