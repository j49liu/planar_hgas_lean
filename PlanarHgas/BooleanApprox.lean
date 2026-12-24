import PlanarHgas.BooleanHalve
import PlanarHgas.ConstantDepth

/-!
# Approximating bounded-depth circuits by polynomials over two elements

Each internal gate contributes at most a fraction 2^(-r) of the cube
to the exceptional set. Degree multiplies by at most r per level.
-/
namespace PlanarHgas.Circuits.Lower
open Finset FixedField BitWords
noncomputable section

variable {n d m r M : ℕ}

def bit (b : Bool) : Bit := if b then 1 else 0

theorem bit_not (b : Bool) : bit (!b) = 1 + bit b := by revert b; decide

def word (x : Cube n) := List.ofFn (fun i => decide (i ∈ x))

@[simp] theorem length_word (x : Cube n) : (word x).length = n := List.length_ofFn

theorem bits (x : Cube n) (i : Fin n) : bit (bitAt (word x) i.val) = mono {i} x := by
  simp [bit,bitAt,word,i.isLt,mono]

def out (c : Circuit Empty n) (x : Cube n) := eval Empty.elim (word x) c

theorem all_spec {a : Fin m → Bool} {z : Bit}
    (h1 : (∀ i, 1 + bit (a i) = 0) → z = 1)
    (h0 : (∃ i, 1 + bit (a i) ≠ 0) → z = 0) :
    z = bit (Op.eval (G := Empty) Empty.elim a .all) := by
  have hi (i) : 1 + bit (a i) = 0 ↔ a i = true := by
    cases a i <;> decide
  simp only [Op.eval,bit,decide_eq_true_eq]
  split
  · exact h1 (fun i => (hi i).mpr (by apply_assumption))
  · exact h0 (by simp only [hi,ne_eq,← not_forall]; assumption)

theorem any_spec {a : Fin m → Bool} {z : Bit}
    (h1 : (∀ i, bit (a i) = 0) → z = 1)
    (h0 : (∃ i, bit (a i) ≠ 0) → z = 0) :
    1 + z = bit (Op.eval (G := Empty) Empty.elim a .any) := by
  have hi (i) : bit (a i) ≠ 0 ↔ a i = true := by cases a i <;> decide
  simp only [Op.eval,bit,decide_eq_true_eq]
  split
  · rw [h0 (by simpa only [hi] using (by assumption : ∃ i, a i = true)),add_zero]
  · rename_i h
    have ht : ∀ i, bit (a i) = 0 := fun i => by_contra (fun hn => h ⟨i,(hi i).mp hn⟩)
    rw [h1 ht]
    decide

private theorem combine {cs : Fin m → Circuit Empty n} {p : Fin m → Fn n}
    (hp : ∀ i, Low d (p i)) (op : Op Empty) (r : ℕ) :
    ∃ (q : Fn n) (s : Finset (Cube n)), Low (r*d) q ∧ 2^r*s.card ≤ 2^n ∧
      ∀ x, x ∉ s → (∀ i, p i x = bit (out (cs i) x)) →
      q x = bit (out (.fan op m cs) x) := by
  cases op with
  | extra g => exact g.elim
  | all =>
    obtain ⟨q,s,hq,h1,h0,_,hb⟩ := amplify (v := fun i => 1 + p i) (fun i => (hp i).flip) r
    refine ⟨q,s,hq,hb,fun x hx he => ?_⟩
    apply all_spec (a := fun i => out (cs i) x)
    · simpa only [Pi.add_apply,Pi.one_apply,he] using (h1 x)
    · simpa only [Pi.add_apply,Pi.one_apply,he] using (h0 x hx)
  | any =>
    obtain ⟨q,s,hq,h1,h0,_,hb⟩ := amplify hp r
    refine ⟨1+q,s,hq.flip,hb,fun x hx he => ?_⟩
    apply any_spec (a := fun i => out (cs i) x)
    · simpa only [he] using h1 x
    · simpa only [he] using h0 x hx

theorem approximate {c : Circuit Empty n} (hc : Fits M d c) (hr : 1 ≤ r) :
    ∃ (p : Fn n) (s : Finset (Cube n)), Low (r^d) p ∧
      2^r * s.card ≤ nodes c * 2^n ∧ ∀ x, x ∉ s → p x = bit (out c x) := by
  induction hc with
  | const =>
    rename_i b
    refine ⟨fun _ => bit b,∅,?_,by simp,fun _ _ => rfl⟩
    cases b
    · exact .zero
    · exact .one
  | input =>
    rename_i i
    refine ⟨mono {i},∅,.mon _ ?_,by simp,fun x _ => (bits x i).symm⟩
    rw [card_singleton]
    exact Nat.one_le_pow _ _ hr
  | @neg d c _ ih =>
    obtain ⟨p,s,hp,hb,he⟩ := ih
    refine ⟨1+p,s,hp.flip.weaken (Nat.pow_le_pow_right hr (Nat.le_succ d)),?_,?_⟩
    · exact hb.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · intro x hx
      exact (congrArg ((1:Bit) + ·) (he x hx)).trans (bit_not _).symm
  | @fan d op m cs _ _ ih =>
    choose p s hp hb he using ih
    obtain ⟨q,t,hq,ht,hc⟩ := combine (cs := cs) hp op r
    rw [pow_succ']
    refine ⟨q,(univ.biUnion s) ∪ t,hq,?_,?_⟩
    · calc
        _ ≤ 2^r * ((∑ i, (s i).card) + t.card) :=
          Nat.mul_le_mul_left _ ((card_union_le ..).trans (Nat.add_le_add card_biUnion_le le_rfl))
        _ = (∑ i, 2^r * (s i).card) + 2^r * t.card := by rw [mul_add,mul_sum]
        _ ≤ (∑ i, nodes (cs i) * 2^n) + 2^n :=
          Nat.add_le_add (sum_le_sum (fun i _ => hb i)) ht
        _ = _ := by rw [nodes,add_mul,one_mul,sum_mul]
    · intro x hx
      simp only [mem_union,mem_biUnion,mem_univ,true_and,not_or,not_exists] at hx
      exact hc x hx.2 (fun i => he i x (hx.1 i))

end
end PlanarHgas.Circuits.Lower
