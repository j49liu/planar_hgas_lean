import PlanarHgas.StackBlocks

/-! Exact time traces and peak register count. -/
namespace PlanarHgas.Stack.Graph
open BitWords

variable {L : Type} {p : L → Instr L}
variable {a b c : L × List Word} {r n m : ℕ}

def Path (p : L → Instr L) (r : ℕ) (a b : L × List Word) (n : ℕ) :=
  (step p)^[n] a = b ∧ ∀ k, k ≤ n → ((step p)^[k] a).2.length ≤ r

namespace Path

theorem zero (h : a.2.length ≤ r) : Path p r a a 0 := by
  exact ⟨rfl,fun k hk => (Nat.eq_zero_of_le_zero hk).symm ▸ h⟩

theorem one (h : step p a = b) (ha : a.2.length ≤ r) (hb : b.2.length ≤ r) :
    Path p r a b 1 := by
  refine ⟨h,fun k hk => ?_⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · exact ha
  · change (step p a).2.length ≤ r
    rwa [h]

theorem mono (h : Path p r a b n) {s : ℕ} (hs : r ≤ s) : Path p s a b n :=
  ⟨h.1,fun k hk => (h.2 k hk).trans hs⟩

theorem trans (h : Path p r a b n) (g : Path p r b c m) : Path p r a c (n+m) := by
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,h.1,g.1]
  intro k hk
  rcases le_total k n with he | he
  · exact h.2 k he
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [Nat.add_comm,Function.iterate_add_apply,h.1]
    exact g.2 u (by omega)

theorem first (h : Path p r a b 1) (g : Path p r b c n) : Path p r a c (n+1) := by
  rw [Nat.add_comm]
  exact h.trans g

theorem final (h : Path p r a b n) (hb : p b.1 = .halt) :
    (∀ k, n ≤ k → (step p)^[k] a = b) ∧ ∀ k, ((step p)^[k] a).2.length ≤ r := by
  have hf : step p b = b := by rw [step,hb]
  have he (k : ℕ) (hk : n ≤ k) : (step p)^[k] a = b := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm,Function.iterate_add_apply,h.1,Function.iterate_fixed hf]
  refine ⟨he,fun k => ?_⟩
  rcases le_total k n with hkn | hkn
  · exact h.2 k hkn
  · rw [he k hkn,← h.1]; exact h.2 n le_rfl

theorem act {d : ℕ} {op : Op} {next : Option Bool → L}
    {s : L} {pre x y : List Word} {k : Option Bool}
    (hp : p s = .act d op next) (hd : pre.length = d)
    (ho : action op x = (k,y)) (hx : d+x.length ≤ r) (hy : d+y.length ≤ r) :
    Path p r (s,pre++x) (next k,pre++y) 1 := by
  apply one
  · subst d
    simp [step,hp,perform,ho]
  · simpa [hd]
  · simpa [hd]

end Path

namespace Block.Linked
variable {d : ℕ} {op : Op} {pre x y : List Word}

theorem single_step {i : Option (single d op).Label → L}
    (h : Linked (single d op) p i) (hd : pre.length = d)
    (ho : action op x = (none,y)) (hx : d+x.length ≤ r) (hy : d+y.length ≤ r) :
    Path p r (i (single d op).entry,pre++x) (i none,pre++y) 1 :=
  Path.act (h ()) hd ho hx hy

variable {test : Option Bool → Bool} {loop : Bool} {a : Option Bool → Block}
  {i : Option (Block.select d test loop a).Label → L} {k : Option Bool}

theorem enter (h : Linked (Block.select d test loop a) p i) (hd : pre.length = d)
    (ho : action .pop x = (k,y)) (hx : d+x.length ≤ r) (hy : d+y.length ≤ r)
    (ht : test k = true) :
    Path p r (i (some none),pre++x) (i (childPort loop a k (a k).entry),pre++y) 1 := by
  simpa only [ht,if_true] using Path.act h.select hd ho hx hy

theorem exit (h : Linked (Block.select d test loop a) p i) (hd : pre.length = d)
    (ho : action .pop x = (k,y)) (hx : d+x.length ≤ r) (hy : d+y.length ≤ r)
    (ht : test k = false) :
    Path p r (i (some none),pre++x) (i none,pre++y) 1 := by
  simpa only [ht,Bool.false_eq_true,if_false] using Path.act h.select hd ho hx hy

end Block.Linked
end PlanarHgas.Stack.Graph
