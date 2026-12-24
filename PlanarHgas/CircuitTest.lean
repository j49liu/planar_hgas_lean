import PlanarHgas.ConstantDepth

/-! Explicit depth and fan-in for Boolean operations, bounded
quantification and tables on pairs of small integers. -/

namespace PlanarHgas.Circuits.Arithmetic

open FixedField BitWords

abbrev TGate (n : ℕ) := Circuit Unit n

noncomputable def val (w : Word) {n : ℕ} (c : TGate n) := eval (fun _ => majority) w c

def Test (n M d : ℕ) (p : Word → Prop) :=
  ∃ c : TGate n, Fits M d c ∧ ∀ w, val w c = true ↔ p w

variable {n M d N e L K : ℕ} {p q : Word → Prop}

def pair (x y : TGate n) (i : Fin 2) := if i.val = 0 then x else y

theorem pair_fits {x y : TGate n} (hx : Fits M d x) (hy : Fits M d y) (i : Fin 2) :
    Fits M d (pair x y i) := by unfold pair; split <;> assumption

theorem Test.mono (h : Test n M d p) (hm : M ≤ N) (hd : d ≤ e) : Test n N e p := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,hc.mono hm hd,he⟩

theorem Test.congr (h : Test n M d p) (he : ∀ w, p w ↔ q w) : Test n M d q :=
  (show p = q from funext fun w => propext (he w)) ▸ h

theorem Test.const (n M d : ℕ) (P : Prop) : Test n M d (fun _ => P) := by
  classical
  exact ⟨.const (decide P),.const,fun w => by simp [val,eval]⟩

theorem Test.not (h : Test n M d p) : Test n M (d+1) (fun w => ¬p w) := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨.neg c,.neg hc,fun w => by simp [← he w,val,eval]⟩

theorem Test.and (hp : Test n M d p) (hq : Test n M d q) (hm : 2 ≤ M) :
    Test n M (d+1) (fun w => p w ∧ q w) := by
  obtain ⟨a,ha,he⟩ := hp
  obtain ⟨b,hb,he'⟩ := hq
  refine ⟨.fan .all 2 (pair a b),.fan hm (pair_fits ha hb),fun w => ?_⟩
  simp only [← he w,← he' w]
  simp [val,eval,Op.eval,pair,Fin.forall_fin_two]

theorem Test.or (hp : Test n M d p) (hq : Test n M d q) (hm : 2 ≤ M) :
    Test n M (d+1) (fun w => p w ∨ q w) := by
  obtain ⟨a,ha,he⟩ := hp
  obtain ⟨b,hb,he'⟩ := hq
  refine ⟨.fan .any 2 (pair a b),.fan hm (pair_fits ha hb),fun w => ?_⟩
  simp only [← he w,← he' w]
  simp [val,eval,Op.eval,pair,Fin.exists_fin_two]

theorem Test.ex {P : ℕ → Word → Prop} (hl : L+1 ≤ M) (h : ∀ i ≤ L, Test n M d (P i)) :
    Test n M (d+1) (fun w => ∃ i ≤ L, P i w) := by
  have hs (i : Fin (L+1)) := h i.val (Nat.le_of_lt_succ i.isLt)
  unfold Test at hs
  choose c hc he using hs
  refine ⟨.fan .any (L+1) c,.fan hl hc,fun w => ?_⟩
  simp only [val,eval,Op.eval,decide_eq_true_eq]
  exact ⟨fun ⟨i,hi⟩ => ⟨i.val,Nat.le_of_lt_succ i.isLt,(he i w).mp hi⟩,
    fun ⟨i,hi,hp⟩ => ⟨⟨i,Nat.lt_succ_of_le hi⟩,(he _ w).mpr hp⟩⟩

theorem Test.all {P : ℕ → Word → Prop} (hl : L+1 ≤ M) (h : ∀ i ≤ L, Test n M d (P i)) :
    Test n M (d+1) (fun w => ∀ i ≤ L, P i w) := by
  have hs (i : Fin (L+1)) := h i.val (Nat.le_of_lt_succ i.isLt)
  unfold Test at hs
  choose c hc he using hs
  refine ⟨.fan .all (L+1) c,.fan hl hc,fun w => ?_⟩
  simp only [val,eval,Op.eval,decide_eq_true_eq]
  exact ⟨fun hp i hi => (he ⟨i,Nat.lt_succ_of_le hi⟩ w).mp (hp _),
    fun hp i => (he i w).mpr (hp _ (Nat.le_of_lt_succ i.isLt))⟩

theorem Test.intEx {P : ℤ → Word → Prop} (hk : 2*K+1 ≤ M)
    (h : ∀ i : ℤ, |i| ≤ K → Test n M d (P i)) :
    Test n M (d+1) (fun w => ∃ i : ℤ, |i| ≤ K ∧ P i w) := by
  apply Test.congr (Test.ex (P := fun i => P ((i:ℤ)-K)) hk
    (fun i hi => h _ (abs_le.mpr (by omega))))
  intro w
  constructor
  · rintro ⟨i,hi,hp⟩
    exact ⟨_,abs_le.mpr (by omega),hp⟩
  · rintro ⟨i,hi,hp⟩
    obtain ⟨hl,hr⟩ := abs_le.mp hi
    exact ⟨(i+K).toNat,by omega,by
      simpa only [Int.toNat_of_nonneg (show 0 ≤ i+K by omega),add_sub_cancel_right] using hp⟩

structure Small (n M d K : ℕ) (x : Word → ℤ) : Prop where
  bound : ∀ w, |x w| ≤ K
  ge : ∀ z : ℤ, |z| ≤ (K:ℤ)+1 → Test n M d (fun w => z ≤ x w)

variable {x y : Word → ℤ}

theorem Small.eq (hx : Small n M d K x) (hm : 2 ≤ M) (z : ℤ) (hz : |z| ≤ K) :
    Test n M (d+2) (fun w => x w = z) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hz
  have ha := (hx.ge z (abs_le.mpr (by omega))).mono le_rfl (Nat.le_succ d)
  have hb := (hx.ge (z+1) (abs_le.mpr (by omega))).not
  exact (ha.and hb hm).congr (by intro w; omega)

theorem Small.table (hx : Small n M d K x) (hy : Small n M d K y)
    (hm : 2 ≤ M) (hk : 2*K+1 ≤ M) (P : ℤ → ℤ → Prop) :
    Test n M (d+6) (fun w => P (x w) (y w)) := by
  let R := fun a b w => (x w = a ∧ y w = b) ∧ P a b
  have hu (a : ℤ) (ha : |a| ≤ K) (b : ℤ) (hb : |b| ≤ K) :
      Test n M (d+4) (R a b) :=
    ((hx.eq hm a ha).and (hy.eq hm b hb) hm).and (Test.const _ _ _ (P a b)) hm
  have h := Test.intEx (P := fun a w => ∃ b : ℤ, |b| ≤ K ∧ R a b w) hk
    (fun a ha => Test.intEx (P := R a) hk (hu a ha))
  apply h.congr
  intro w
  exact ⟨fun ⟨_,_,_,_,⟨ha,hb⟩,hh⟩ => by rw [ha,hb]; exact hh,
    fun hh => ⟨_,hx.bound w,_,hy.bound w,⟨rfl,rfl⟩,hh⟩⟩

end PlanarHgas.Circuits.Arithmetic
