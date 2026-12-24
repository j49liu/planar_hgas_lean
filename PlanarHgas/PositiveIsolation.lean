import PlanarHgas.SelectDisk
import PlanarHgas.MahlerSeparation
import Mathlib.Data.Finset.Sort

/-! Isolate every distinct positive root, allowing repeated roots.
A Sturm query at each dyadic midpoint determines the next bit of the
cell containing the selected root. Extend the final cell on both sides
to keep roots off the endpoints, including roots at dyadic midpoints. -/

namespace PlanarHgas.PositiveIsolation
open DenseRat Polynomial

noncomputable def roots (a : List ℤ) : Finset ℝ :=
  (poly (asRat a)).roots.toFinset.filter (0 < ·)

def count (a : List ℤ) : ℕ :=
  (Sturm.positive (asRat a) [0,1] / 4).toNat

theorem count_eq {a : List ℤ} (ha : poly (asRat a) ≠ 0) : count a = (roots a).card := by
  rw [count,Sturm.positive_spec ha]
  simp [poly_cons,roots]

theorem rank (s : Finset ℝ) (i : Fin s.card) :
    (s.filter (· < s.orderEmbOfFin rfl i)).card = i.val := by
  let e := s.orderEmbOfFin rfl
  have he : Finset.univ.image e = s := s.image_orderEmbOfFin_univ rfl
  have hf : (Finset.univ.filter (fun j => e j < e i)) = Finset.Iio i := by
    ext j
    simp
  calc
    _ = ((Finset.univ.image e).filter (· < e i)).card := by rw [he]
    _ = _ := by rw [Finset.filter_image,Finset.card_image_of_injective _ e.injective,hf,
      Fin.card_Iio]

theorem before {a : List ℤ} (ha : poly (asRat a) ≠ 0) (i : Fin (roots a).card)
    {t : ℚ} (ht : 0 < t) :
    (i.val : ℤ) < Sturm.intervalCount (asRat a) 0 t ↔
      (roots a).orderEmbOfFin rfl i < (t : ℝ) := by
  let s := roots a
  let x := s.orderEmbOfFin rfl i
  have hx : x ∈ s := s.orderEmbOfFin_mem rfl i
  have he : Sturm.intervalCount (asRat a) 0 t =
      ((s.filter (· < (t:ℝ))).card : ℤ) := by
    rw [Sturm.intervalCount_spec ha ht]
    simp [s,roots,Finset.filter_filter,Set.mem_Ioo]
  rw [he,Int.ofNat_lt,← rank s i]
  change (s.filter (· < x)).card < _ ↔ x < _
  constructor
  · intro h
    by_contra! ht'
    exact h.not_ge (Finset.card_le_card (Finset.monotone_filter_right _ (fun y _ hy =>
      hy.trans_le ht')))
  · intro hl
    apply Finset.card_lt_card
    refine ⟨fun y hy => ?_,fun h => ?_⟩
    · obtain ⟨hy,hle⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy,hle.trans hl⟩
    · exact lt_irrefl x (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hx,hl⟩))).2

/-- Scale the initial search interval with the coefficient bound. -/
def height (a : List ℤ) : ℚ := 2^(Slp.Emit.bits a+1)

private theorem complex_root {a : List ℤ} {x : ℝ} (hx : (poly (asRat a)).eval x = 0) :
    ((intPoly a).map (algebraMap ℤ ℂ)).eval (x:ℂ) = 0 := by
  rw [← cast_intPoly] at hx
  rw [IsScalarTower.algebraMap_eq ℤ ℝ ℂ,← Polynomial.map_map,eval_map]
  change eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ x) _ = 0
  rw [eval₂_at_apply,hx,map_zero]

theorem root_le {a : List ℤ} (ha : poly (asRat a) ≠ 0) {x : ℝ} (hx : x ∈ roots a) :
    x ≤ (height a : ℝ) := by
  have hn : intPoly a ≠ 0 := fun e => ha (by rw [← cast_intPoly,e,Polynomial.map_zero])
  have hz := complex_root ((mem_roots ha).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1))
  have hm := FactorHeight.cauchy_integer hn (Slp.Emit.bits_bound _) (z := (x:ℂ))
    (Multiset.mem_toFinset.mpr ((mem_roots ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℂ)).mpr hn)).mpr hz))
  rw [Complex.norm_real,Real.norm_eq_abs] at hm
  apply (le_abs_self x).trans (hm.trans ?_)
  unfold height
  push_cast
  rw [pow_succ]
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := Slp.Emit.bits a)]

/-- The state (m,d) holds the cell [mH/d,(m+1)H/d]. -/
def midpoint (a : List ℤ) (s : ℕ × ℕ) : ℚ :=
  (2*(s.1:ℚ)+1)*height a/(2*(s.2:ℚ))

def step (a : List ℤ) (j : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if (j : ℤ) < Sturm.intervalCount (asRat a) 0 (midpoint a s) then (2*s.1,2*s.2)
  else (2*s.1+1,2*s.2)

def cell (a : List ℤ) (j k : ℕ) : ℕ × ℕ := (step a j)^[k] (0,1)

theorem cell_size (a : List ℤ) (j k : ℕ) :
    (cell a j k).1 < 2^k ∧ (cell a j k).2 = 2^k := by
  induction k with
  | zero => exact ⟨Nat.zero_lt_one,rfl⟩
  | succ k ih =>
    rw [cell,Function.iterate_succ_apply',← cell,step,pow_succ]
    split <;> dsimp <;> omega

theorem cell_spec {a : List ℤ} (ha : poly (asRat a) ≠ 0) (i : Fin (roots a).card)
    (k : ℕ) :
    let x := (roots a).orderEmbOfFin rfl i
    let s := cell a i.val k
    (s.1:ℝ) * (height a:ℝ) ≤ x * (s.2:ℝ) ∧ x * (s.2:ℝ) ≤ ((s.1:ℝ)+1) * (height a:ℝ) := by
  let x := (roots a).orderEmbOfFin rfl i
  have hx : x ∈ roots a := (roots a).orderEmbOfFin_mem rfl i
  induction k with
  | zero =>
    simpa [cell] using And.intro (Finset.mem_filter.mp hx).2.le (root_le ha hx)
  | succ k ih =>
    let s := cell a i.val k
    have hd : 0 < s.2 := (cell_size a i.val k).2.symm ▸ (by positivity : 0 < (2:ℕ)^k)
    have hm : 0 < midpoint a s := by unfold midpoint height; positivity
    have he := before ha i hm
    rw [midpoint] at he
    push_cast at he
    rw [lt_div_iff₀ (by positivity)] at he
    change (s.1:ℝ)*height a ≤ x*(s.2:ℝ) ∧ x*(s.2:ℝ) ≤ ((s.1:ℝ)+1)*height a at ih
    dsimp only
    rw [cell,Function.iterate_succ_apply',← cell,step]
    split
    · rename_i h
      have ht := he.mp h
      dsimp only
      push_cast
      constructor <;> linarith [ih.1]
    · rename_i h
      have ht := not_lt.mp (mt he.mpr h)
      dsimp only
      push_cast
      constructor <;> linarith [ih.2]

def rounds (a : List ℤ) : ℕ := Slp.Emit.bits a + 1 + sepBits a + 2

def interval (a : List ℤ) (j : ℕ) : ℚ × ℚ :=
  let s := cell a j (rounds a)
  let h := height a / (s.2:ℚ)
  (((s.1:ℚ)-1)*h,((s.1:ℚ)+2)*h)

theorem interval_spec {a : List ℤ} (ha : poly (asRat a) ≠ 0) (i : Fin (roots a).card) :
    let s := interval a i.val
    (RootLabel.mk (intPoly a) s.1 s.2).represents ((roots a).orderEmbOfFin rfl i) := by
  let x := (roots a).orderEmbOfFin rfl i
  let s := cell a i.val (rounds a)
  let h := (height a:ℝ)/(s.2:ℝ)
  let u := ((s.1:ℝ)-1)*h
  let v := ((s.1:ℝ)+2)*h
  have hx : x ∈ roots a := (roots a).orderEmbOfFin_mem rfl i
  have hr : (poly (asRat a)).eval x = 0 :=
    (mem_roots ha).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
  have hd : (s.2:ℝ) = 2^rounds a := by exact_mod_cast (cell_size a i.val (rounds a)).2
  have hp : 0 < (s.2:ℝ) := by rw [hd]; positivity
  have hH : 0 < (height a:ℝ) := by unfold height; positivity
  have hw : 3*h < 1/(2:ℝ)^sepBits a := by
    unfold h height
    rw [hd,rounds,pow_add,pow_add]
    push_cast
    field_simp
    rw [pow_add, pow_succ]
    linarith [show 0 < (2:ℝ)^Slp.Emit.bits a * 2^sepBits a by positivity]
  obtain ⟨h₁,h₂⟩ := cell_spec ha i (rounds a)
  have hu : u < x := by
    unfold u h
    rw [← mul_div_assoc,div_lt_iff₀ hp]
    linarith
  have hv : x < v := by
    unfold v h
    rw [← mul_div_assoc,lt_div_iff₀ hp]
    linarith
  have hsep : v-u < 1/(2:ℝ)^sepBits a := by
    unfold u v
    linarith
  have uniq (y : ℝ) (hy : y ∈ Set.Icc u v) (he : (poly (asRat a)).eval y = 0) : y = x := by
    by_contra hne
    have hgap := sepBits_bound ha (complex_root he) (complex_root hr)
      (Complex.ofReal_injective.ne hne)
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hgap
    exact hgap.not_ge ((abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans hsep.le)
  simp only [interval,RootLabel.represents,cast_intPoly]
  push_cast
  refine ⟨⟨hu,hv⟩,?_,?_,hr,fun y hy => uniq y (Set.Ioo_subset_Icc_self hy)⟩
  · exact fun e => hu.ne (uniq u (Set.left_mem_Icc.mpr (hu.trans hv).le) e)
  · exact fun e => hv.ne' (uniq v (Set.right_mem_Icc.mpr (hu.trans hv).le) e)

end PlanarHgas.PositiveIsolation
