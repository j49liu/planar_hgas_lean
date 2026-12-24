import PlanarHgas.CircuitTest

/-! A signed sum of Boolean outputs with small integer weights can
be compared with any small threshold using one majority gate. We count
every repeated input and offset bit in its fan-in. -/

namespace PlanarHgas.Circuits.Arithmetic

open BitWords FixedField

variable {n M d K T B : ℕ}

structure Atom (n : ℕ) where
  gate : TGate n
  negative : Bool
  exponent : ℕ

noncomputable def Atom.sign (a : Atom n) (w : Word) : ℤ :=
  if val w a.gate then (if a.negative then -1 else 1) else 0

noncomputable def weighted (xs : List (Atom n)) (f : Atom n → ℕ) (w : Word) : ℤ :=
  (xs.map (fun a => a.sign w * (f a : ℤ))).sum

private noncomputable def score (cs : List (TGate n)) (w : Word) : ℤ :=
  (cs.map (fun c => if val w c then (1:ℤ) else -1)).sum

private theorem score_append (a b : List (TGate n)) (w : Word) :
    score (a++b) w = score a w + score b w := by simp [score]

private theorem score_count (a : List (TGate n)) (w : Word) :
    score a w = 2 * ((a.map (val w)).count true : ℤ) - a.length := by
  induction a with
  | nil => simp [score]
  | cons c a ih =>
    change (if val w c then (1:ℤ) else -1) + score a w = _
    cases h : val w c <;> simp [h,ih] <;> omega

private theorem threshold {a : List (TGate n)} (hp : 0 < a.length) (hl : a.length ≤ M)
    (hc : ∀ c ∈ a, Fits M d c) : Test n M (d+1) (fun w => 0 ≤ score a w) := by
  refine ⟨.fan (.extra ()) a.length a.get, .fan hl (fun i => hc _ (List.get_mem _ i)),?_⟩
  intro w
  have he : List.ofFn (fun i => val w (a.get i)) = a.map (val w) := by
    rw [show (fun i => val w (a.get i)) = val w ∘ a.get from rfl,← List.map_ofFn,List.ofFn_get]
  simp only [val] at he
  simp only [val,eval,Op.eval,decide_eq_true_eq,he,majority,List.length_map,and_iff_right hp]
  rw [score_count]
  unfold val
  omega

private def copies (a : Atom n) (m : ℕ) : List (TGate n) :=
  List.replicate m (if a.negative then .neg a.gate else a.gate) ++
    List.replicate m (.const (!a.negative))

private theorem copies_score (a : Atom n) (m : ℕ) (w : Word) :
    score (copies a m) w = 2 * (a.sign w * m) := by
  obtain ⟨c,b,e⟩ := a
  cases b <;> cases he : eval (fun _ : Unit => majority) w c <;>
    simp [copies,score,List.sum_replicate,Atom.sign,val,eval,he] <;> ring

private theorem copies_fits {a : Atom n} (ha : Fits M d a.gate) (m : ℕ) :
    ∀ c ∈ copies a m, Fits M (d+1) c := by
  intro c hc
  simp only [copies,List.mem_append,List.mem_replicate] at hc
  rcases hc with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · split
    · exact .neg ha
    · exact ha.mono le_rfl (by omega)
  · exact .const

private theorem compile_weights {xs : List (Atom n)} (f : Atom n → ℕ)
    (hc : ∀ a ∈ xs, Fits M d a.gate) (hf : ∀ a ∈ xs, f a ≤ B) :
    ∃ cs : List (TGate n), cs.length ≤ 2*(xs.length*B) ∧ (∀ c ∈ cs, Fits M (d+1) c) ∧
      ∀ w, score cs w = 2 * weighted xs f w := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp,by simp [weighted,score]⟩
  | cons a xs ih =>
    obtain ⟨cs,hl,ht,he⟩ := ih (fun x hx => hc _ (List.mem_cons_of_mem _ hx))
      (fun x hx => hf _ (List.mem_cons_of_mem _ hx))
    refine ⟨copies a (f a) ++ cs,?_,?_,?_⟩
    · have := hf a List.mem_cons_self
      simp only [copies,List.length_append,List.length_replicate,List.length_cons,Nat.succ_mul]
      omega
    · intro c hh
      exact (List.mem_append.mp hh).elim (copies_fits (hc a List.mem_cons_self) _ c) (ht c)
    · intro w
      rw [score_append,copies_score,he]
      simp [weighted,mul_add]

private def offset (n : ℕ) (z : ℤ) : List (TGate n) :=
  .const true :: .const false :: List.replicate (2*z.natAbs) (.const (decide (z < 0)))

private theorem offset_score (n : ℕ) (z : ℤ) (w : Word) : score (offset n z) w = -2*z := by
  by_cases hz : z < 0
  · simp [offset,score,List.sum_replicate,val,eval,hz,abs_of_neg hz]
  · simp [offset,score,List.sum_replicate,val,eval,hz,abs_of_nonneg (le_of_not_gt hz)]

private theorem offset_fits (z : ℤ) : ∀ c ∈ offset n z, Fits M d c := by
  intro c hc
  simp only [offset,List.mem_cons,List.mem_replicate] at hc
  rcases hc with rfl | rfl | ⟨_,rfl⟩ <;> exact .const

theorem weighted_small {xs : List (Atom n)} (f : Atom n → ℕ)
    (hc : ∀ a ∈ xs, Fits M d a.gate) (hf : ∀ a ∈ xs, f a ≤ B)
    (hk : xs.length*B ≤ K) (hm : 4*K+4 ≤ M) : Small n M (d+2) K (weighted xs f) := by
  obtain ⟨cs,hl,ht,he⟩ := compile_weights f hc hf
  constructor
  · intro w
    have hu := List.count_le_length (a := true) (l := cs.map (val w))
    rw [List.length_map] at hu
    have hv := score_count cs w
    rw [he] at hv
    apply abs_le.mpr
    omega
  · intro z hz
    have hs : (cs ++ offset n z).length = cs.length + (2*z.natAbs + 2) := by simp [offset]
    have ht' : ∀ c ∈ cs ++ offset n z, Fits M (d+1) c :=
      fun c h => (List.mem_append.mp h).elim (ht c) (offset_fits z c)
    have hab : (z.natAbs : ℤ) ≤ K + (1:ℤ) := by rwa [Int.natCast_natAbs]
    apply (threshold (by omega) (by omega) ht').congr
    intro w
    simp only [score_append,he,offset_score]
    omega

end PlanarHgas.Circuits.Arithmetic
