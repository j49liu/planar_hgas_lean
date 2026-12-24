import PlanarHgas.FixedField
import PlanarHgas.FixedDegree

/-! The three position rules in Lemma 5.3. A wire depends only on the
input length and output position. Input indices are zero-based, while
the positions in the Sidon construction use the one-based index i. -/

namespace PlanarHgas.FixedField
open BitWords Finset Counting

def majority (w : Word) : Prop := 0 < w.length ∧ w.length ≤ 2 * w.count true

def vote (w : Word) (i : ℕ) : ℕ := (bitAt w (i-1)).toNat

theorem vote_bound (w : Word) : ∀ i ∈ Icc 1 w.length, vote w i ≤ 1 :=
  fun _ _ => Bool.toNat_le _

theorem vote_sum (w : Word) : (∑ i ∈ Icc 1 w.length, vote w i) = w.count true := by
  have he : (∑ i ∈ range w.length, (bitAt w i).toNat) =
      ∑ i ∈ Icc 1 w.length, vote w i := by
    apply sum_bij (fun i _ => i+1)
    · intro i hi
      rw [mem_range] at hi
      exact mem_Icc.mpr ⟨by omega, hi⟩
    · intro _ _ _ _ h; omega
    · intro j hj
      obtain ⟨_,_⟩ := mem_Icc.mp hj
      exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
    · intro i _; simp [vote]
  rw [← he]
  clear he
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.length_cons, sum_range_succ', List.count_cons]
    have h : ∀ i, bitAt (b::w) (i+1) = bitAt w i := by intro i; simp [bitAt]
    simp only [h,ih]
    cases b <;> simp [bitAt]

inductive Wire (n : ℕ)
  | fixed (b : Bool)
  | source (i : Fin n)
  deriving DecidableEq, Repr

def Wire.eval {n : ℕ} (w : Word) : Wire n → Bool
  | .fixed b => b
  | .source i => bitAt w i.val

def pick (n : ℕ) (p : ℕ → Bool) : Wire n :=
  match (List.finRange n).find? (fun i => p (i.val+1)) with
  | none => .fixed false
  | some i => .source i

def Unique (n : ℕ) (p : ℕ → Bool) : Prop :=
  ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, p i = true → p j = true → i = j

private theorem index_mem {n : ℕ} (i : Fin n) : i.val+1 ∈ Icc 1 n :=
  mem_Icc.mpr ⟨by omega,i.isLt⟩

theorem pick_source {n : ℕ} {p : ℕ → Bool} (hu : Unique n p) (i : Fin n) :
    pick n p = .source i ↔ p (i.val+1) = true := by
  unfold pick
  cases h : (List.finRange n).find? (fun j => p (j.val+1)) with
  | none =>
    exact iff_of_false (by simp) (List.find?_eq_none.mp h i (List.mem_finRange _))
  | some j =>
    have hj : p (j.val+1) = true := List.find?_some (p := fun i : Fin n => p (i.val+1)) h
    simp only [Wire.source.injEq]
    exact ⟨fun he => he ▸ hj, fun hi =>
      Fin.ext (Nat.succ.inj (hu _ (index_mem j) _ (index_mem i) hj hi))⟩

theorem pick_eval (w : Word) {p : ℕ → Bool} (hu : Unique w.length p) :
    (pick w.length p).eval w = true ↔ ∃ i ∈ Icc 1 w.length, vote w i = 1 ∧ p i = true := by
  constructor
  · cases h : pick w.length p with
    | fixed b =>
      unfold pick at h
      split at h <;> simp_all [Wire.eval]
    | source i =>
      intro hi
      exact ⟨_,index_mem i,by simpa [vote,Wire.eval] using hi,(pick_source hu i).mp h⟩
  rintro ⟨j,hj,hv,hp⟩
  obtain ⟨_,_⟩ := mem_Icc.mp hj
  let i : Fin w.length := ⟨j-1,by omega⟩
  have hi : i.val+1 = j := by unfold i; simp; omega
  rw [(pick_source hu i).mpr (hi.symm ▸ hp)]
  exact Bool.toNat_eq_one.mp hv

def k (n : ℕ) := n.log2 + 1

def threshold (n : ℕ) := (n+1)/2

def aAt (n r i : ℕ) : Bool := decide (k n * sigma n i = r)

def anyIndex (n : ℕ) (p : ℕ → Bool) := (List.range n).any (fun i => p (i+1))

theorem anyIndex_spec (n : ℕ) (p : ℕ → Bool) :
    anyIndex n p = true ↔ ∃ i ∈ Icc 1 n, p i = true := by
  simp only [anyIndex,List.any_eq_true,List.mem_range,mem_Icc]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i+1,⟨by omega,hi⟩,h⟩
  · rintro ⟨i,⟨hi,hi'⟩,h⟩
    exact ⟨i-1,by omega,by rwa [Nat.sub_add_cancel hi]⟩

def highAt (n r i : ℕ) : Bool :=
  anyIndex n (fun j => decide (j < i ∧ position n (k n) (i,j) = r))

theorem aAt_unique (n r : ℕ) : Unique n (aAt n r) := by
  intro i _ j _ hi hj
  rw [aAt,decide_eq_true_eq] at hi hj
  exact (sigma_strictMono n).injective
    (Nat.eq_of_mul_eq_mul_left (show 0 < k n from Nat.succ_pos _) (hi.trans hj.symm))

theorem highAt_unique (n r : ℕ) : Unique n (highAt n r) := by
  intro i hi j hj hi' hj'
  simp only [highAt,anyIndex_spec,decide_eq_true_eq] at hi' hj'
  obtain ⟨l,hl,hli,he⟩ := hi'
  obtain ⟨m,hm,hmj,hf⟩ := hj'
  have h := position_unique (n := n) (k := k n) (p := (i,l)) (q := (j,m))
    (Nat.succ_pos _) (mem_Icc.mp hi).2 (mem_Icc.mp hl).2 (mem_Icc.mp hj).2 (mem_Icc.mp hm).2
    hli.ne' (he.trans hf.symm)
  exact congrArg Prod.fst h

def wireA (n r : ℕ) : Wire n := pick n (aAt n r)

def wireE (n r : ℕ) : Wire n :=
  .fixed (anyIndex n (fun j => decide (k n * (sigma n n - sigma n j) = r)))

def wireB (n r : ℕ) : Wire n :=
  if r < k n * sigma n n then .fixed true
  else if r < k n * (sigma n n + 1) then
    .fixed ((threshold n - 1).testBit (r - k n * sigma n n))
  else pick n (highAt n r)

theorem wireA_spec (w : Word) (r : ℕ) :
    (wireA w.length r).eval w = (Counting.a w.length (k w.length) (vote w)).testBit r := by
  rw [Bool.eq_iff_iff,wireA,pick_eval w (aAt_unique _ _),
    a_testBit (show 0 < k w.length from Nat.succ_pos _) (vote_bound w)]
  simp [aAt]

theorem wireE_spec (w : Word) (r : ℕ) :
    (wireE w.length r).eval w = (e w.length (k w.length)).testBit r := by
  rw [Bool.eq_iff_iff,wireE,Wire.eval,anyIndex_spec,
    e_testBit _ (show 0 < k w.length from Nat.succ_pos _)]
  simp

theorem wireB_spec (w : Word) (hn : 0 < w.length) (r : ℕ) :
    (wireB w.length r).eval w =
      (Counting.b w.length (k w.length) (threshold w.length) (vote w)).testBit r := by
  have ht : 0 < threshold w.length := by unfold threshold; omega
  have hk : threshold w.length < 2 ^ k w.length :=
    (show threshold w.length ≤ w.length by unfold threshold; omega).trans_lt Nat.lt_log2_self
  rw [Bool.eq_iff_iff,wireB,b_testBit ht hk (vote_bound w)]
  split
  · simp [Wire.eval]
  split
  · rfl
  rw [pick_eval w (highAt_unique _ _)]
  simp only [highAt,anyIndex_spec,decide_eq_true_eq,highPairs,mem_filter,mem_product]
  constructor
  · rintro ⟨i,hi,hv,j,hj,hlt,he⟩
    exact ⟨(i,j),⟨⟨hi,hj⟩,hlt⟩,hv,he⟩
  · rintro ⟨⟨i,j⟩,⟨⟨hi,hj⟩,hlt⟩,hv,he⟩
    exact ⟨i,hi,hv,j,hj,hlt,he⟩

end PlanarHgas.FixedField
