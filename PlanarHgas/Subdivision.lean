import PlanarHgas.TaylorPoint
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! Square subdivision with a Boolean retention test.

Each retained centre has rational coordinates. Closed child squares cover
their parent. A packing argument bounds the number of retained squares
independently of the subdivision depth. -/

namespace PlanarHgas.Subdivision

def halfWidth (R : ℚ) (k : ℕ) : ℚ := R / 2^k

@[simp] theorem halfWidth_zero (R : ℚ) : halfWidth R 0 = R := by simp [halfWidth]

theorem halfWidth_succ (R : ℚ) (k : ℕ) :
    halfWidth R (k+1) = halfWidth R k / 2 := by rw [halfWidth, halfWidth, pow_succ, div_div]

theorem halfWidth_pos {R : ℚ} (hR : 0 < R) (k : ℕ) : 0 < halfWidth R k := by
  unfold halfWidth
  positivity

/-- The parameter s is the half-width of a child. -/
def children (s : ℚ) (c : Point) : List Point :=
  [(c.1 - s, c.2 - s), (c.1 - s, c.2 + s), (c.1 + s, c.2 - s), (c.1 + s, c.2 + s)]

def boxes (keep : Point → ℚ → Bool) (R : ℚ) : ℕ → List Point
  | 0 => [(0, 0)].filter (fun c => keep c R)
  | k + 1 =>
    let s := halfWidth R (k+1)
    ((boxes keep R k).flatMap (children s)).filter (fun c => keep c s)

def Inside (z : ℂ) (c : Point) (r : ℚ) : Prop :=
  |z.re - c.1| ≤ (r : ℝ) ∧ |z.im - c.2| ≤ (r : ℝ)

theorem Inside.norm_le {z : ℂ} {c : Point} {r : ℚ} (h : Inside z c r) :
    ‖z - embed c‖ ≤ 2 * (r : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, embed_re, embed_im, two_mul]
  exact add_le_add h.1 h.2

private theorem child_coord {x : ℝ} {a r : ℚ} (h : |x - a| ≤ (r : ℝ)) :
    ∃ b : ℚ, (b = a - r/2 ∨ b = a + r/2) ∧ |x - b| ≤ ((r/2 : ℚ) : ℝ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rcases le_total x (a : ℝ) with he | he
  · refine ⟨_, Or.inl rfl, ?_⟩
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨_, Or.inr rfl, ?_⟩
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Inside.child {z : ℂ} {c : Point} {r : ℚ} (h : Inside z c r) :
    ∃ d ∈ children (r/2) c, Inside z d (r/2) := by
  obtain ⟨x,hx,hex⟩ := child_coord h.1
  obtain ⟨y,hy,hey⟩ := child_coord h.2
  refine ⟨(x,y), ?_, hex, hey⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [children]

variable {keep : Point → ℚ → Bool} {R : ℚ} {S : Finset ℂ} {K : ℝ}

theorem boxes_cover_square (hR : 0 < R)
    (hS : ∀ z ∈ S, |z.re| ≤ (R : ℝ) ∧ |z.im| ≤ (R : ℝ))
    (hc : ∀ c (r : ℚ), 0 < r → (∃ z ∈ S, ‖z - embed c‖ ≤ 2 * (r : ℝ)) → keep c r = true)
    (k : ℕ) : ∀ z ∈ S, ∃ c ∈ boxes keep R k, Inside z c (halfWidth R k) := by
  intro z hz
  induction k with
  | zero =>
    have h : Inside z (0,0) R := by simpa [Inside] using hS z hz
    rw [boxes,halfWidth_zero]
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_cons_self, hc _ _ hR ⟨z,hz,h.norm_le⟩⟩,h⟩
  | succ k ih =>
    obtain ⟨c,hc',hi⟩ := ih
    obtain ⟨d,hd,hj⟩ := hi.child
    rw [← halfWidth_succ] at hd hj
    refine ⟨d,?_,hj⟩
    rw [boxes]
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨c,hc',hd⟩,
      hc _ _ (halfWidth_pos hR _) ⟨z,hz,hj.norm_le⟩⟩

theorem boxes_cover (hR : 0 < R)
    (hS : ∀ z ∈ S, |z.re| ≤ (R : ℝ) ∧ |z.im| ≤ (R : ℝ))
    (hc : ∀ c (r : ℚ), 0 < r → (∃ z ∈ S, ‖z - embed c‖ ≤ 2 * (r : ℝ)) → keep c r = true)
    (k : ℕ) : ∀ z ∈ S, ∃ c ∈ boxes keep R k, ‖z - embed c‖ ≤ 2 * (halfWidth R k : ℝ) := by
  intro z hz
  obtain ⟨c,hc',hi⟩ := boxes_cover_square hR hS hc k z hz
  exact ⟨c,hc',hi.norm_le⟩

theorem boxes_kept {k : ℕ} {c : Point} (h : c ∈ boxes keep R k) :
    keep c (halfWidth R k) = true := by
  cases k with
  | zero => rw [boxes] at h; rw [halfWidth_zero]; exact (List.mem_filter.mp h).2
  | succ k => rw [boxes] at h; exact (List.mem_filter.mp h).2

theorem boxes_near (hR : 0 < R)
    (hs : ∀ c (r : ℚ), 0 < r → keep c r = true → ∃ z ∈ S, ‖z - embed c‖ < K * (r : ℝ))
    (k : ℕ) : ∀ c ∈ boxes keep R k, ∃ z ∈ S, ‖z - embed c‖ < K * (halfWidth R k : ℝ) :=
  fun c h => hs c _ (halfWidth_pos hR k) (boxes_kept h)

/-- Two distinct squares at the same depth have disjoint interiors. -/
def Separated (r : ℚ) (a b : Point) : Prop :=
  2*r ≤ |a.1 - b.1| ∨ 2*r ≤ |a.2 - b.2|

private theorem siblings (s : ℚ) (c : Point) :
    (children s c).Pairwise (Separated s) := by
  have h (x : ℚ) : 2*s ≤ |x-s-(x+s)| := by
    rw [show x-s-(x+s) = -(2*s) by ring, abs_neg]
    exact le_abs_self _
  simp [children, List.pairwise_cons, Separated, h]

private theorem child_offset {s : ℚ} (hs : 0 < s) {c d : Point}
    (h : d ∈ children s c) : |d.1 - c.1| ≤ s ∧ |d.2 - c.2| ≤ s := by
  simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [sub_sub_cancel_left, abs_of_pos hs]

private theorem gap {s a b x y : ℚ} (h : 2*s ≤ |a-b|)
    (hx : |x-a| ≤ s/2) (hy : |y-b| ≤ s/2) : 2*(s/2) ≤ |x-y| := by
  obtain ⟨_,_⟩ := abs_le.mp hx
  obtain ⟨_,_⟩ := abs_le.mp hy
  rcases le_abs.mp h with h | h
  · exact le_abs.mpr (Or.inl (by linarith))
  · exact le_abs.mpr (Or.inr (by linarith))

theorem boxes_separated (keep : Point → ℚ → Bool) (hR : 0 < R) (k : ℕ) :
    (boxes keep R k).Pairwise (Separated (halfWidth R k)) := by
  induction k with
  | zero =>
    rw [boxes]
    exact List.Pairwise.filter _ (List.pairwise_singleton _ _)
  | succ k ih =>
    rw [boxes]
    apply List.Pairwise.filter
    refine List.pairwise_flatMap.mpr ⟨fun c _ => siblings _ c, ?_⟩
    apply ih.imp
    intro a b h x hx y hy
    obtain ⟨hx₁,hx₂⟩ := child_offset (halfWidth_pos hR _) hx
    obtain ⟨hy₁,hy₂⟩ := child_offset (halfWidth_pos hR _) hy
    rw [halfWidth_succ] at hx₁ hx₂ hy₁ hy₂ ⊢
    exact h.imp (fun e => gap e hx₁ hy₁) (fun e => gap e hx₂ hy₂)

theorem boxes_nodup (keep : Point → ℚ → Bool) (hR : 0 < R) (k : ℕ) :
    (boxes keep R k).Nodup := by
  apply (boxes_separated keep hR k).imp
  intro a b h he
  have hr := halfWidth_pos hR k
  subst b
  simp [Separated] at h
  linarith

private theorem floor_mem {r x : ℝ} (hr : 0 < r) (h : |x| < K*r) :
    ⌊x/r⌋ ∈ Finset.Icc (-(⌈K⌉₊ : ℤ)) (⌈K⌉₊ : ℤ) := by
  have he := Nat.le_ceil K
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  rw [Finset.mem_Icc, Int.le_floor, Int.floor_le_iff]
  push_cast
  constructor
  · apply (le_div_iff₀ hr).mpr
    rw [neg_mul]
    exact (neg_le_neg (mul_le_mul_of_nonneg_right he hr.le)).trans hl.le
  · exact ((div_lt_iff₀ hr).mpr hu).trans_le (by linarith)

private theorem floor_gap {r a b : ℚ} {x : ℝ} (hr : 0 < r) (h : 2*r ≤ |a-b|) :
    ⌊(x-a) / (r : ℝ)⌋ ≠ ⌊(x-b) / (r : ℝ)⌋ := by
  intro he
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have bounds (c : ℚ) :=
    And.intro ((le_div_iff₀ hr').mp (Int.floor_le ((x-c) / (r : ℝ))))
      ((div_lt_iff₀ hr').mp (Int.lt_floor_add_one ((x-c) / (r : ℝ))))
  obtain ⟨ha,ha'⟩ := bounds a
  obtain ⟨hb,hb'⟩ := bounds b
  rw [he] at ha ha'
  have hh : 2*(r : ℝ) ≤ |(a : ℝ) - b| := by exact_mod_cast h
  rcases le_abs.mp hh with hs | hs <;> linarith

/-- Assign each centre to one nearby root and two integer bins for
the signed coordinate offsets in units of r. Separation makes this
assignment injective, including when a root lies on a grid line. -/
theorem packing_bound {cs : List Point} {r : ℚ} (hr : 0 < r)
    (hp : cs.Pairwise (Separated r))
    (hn : ∀ c ∈ cs, ∃ z ∈ S, ‖z - embed c‖ < K * (r : ℝ)) :
    cs.length ≤ S.card * (2 * ⌈K⌉₊ + 1)^2 := by
  classical
  choose! z hz hb using hn
  let I := Finset.Icc (-(⌈K⌉₊ : ℤ)) (⌈K⌉₊ : ℤ)
  let f (c : Point) :=
    (z c, ⌊((z c).re - c.1) / (r : ℝ)⌋, ⌊((z c).im - c.2) / (r : ℝ)⌋)
  have hd : (cs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply hp.imp
    intro a b hs he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    obtain ⟨hx,hy⟩ := Prod.mk.inj h₂
    rw [h₁] at hx hy
    rcases hs with h | h
    · exact floor_gap hr h hx
    · exact floor_gap hr h hy
  have hs : (cs.map f).toFinset ⊆ S ×ˢ I ×ˢ I := by
    intro t ht
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    have hx := (Complex.abs_re_le_norm _).trans_lt (hb c hc)
    have hy := (Complex.abs_im_le_norm _).trans_lt (hb c hc)
    rw [Complex.sub_re, embed_re] at hx
    rw [Complex.sub_im, embed_im] at hy
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    exact Finset.mem_product.mpr ⟨hz c hc,
      Finset.mem_product.mpr ⟨floor_mem hr' hx, floor_mem hr' hy⟩⟩
  have hi : I.card = 2 * ⌈K⌉₊ + 1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  have h := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hd, List.length_map, Finset.card_product,
    Finset.card_product, hi, ← sq] at h
  exact h

theorem boxes_length (hR : 0 < R)
    (hs : ∀ c (r : ℚ), 0 < r → keep c r = true → ∃ z ∈ S, ‖z - embed c‖ < K * (r : ℝ))
    (k : ℕ) : (boxes keep R k).length ≤ S.card * (2 * ⌈K⌉₊ + 1)^2 :=
  packing_bound (halfWidth_pos hR k) (boxes_separated keep hR k) (boxes_near hR hs k)

end PlanarHgas.Subdivision
