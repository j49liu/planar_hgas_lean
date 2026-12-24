import PlanarHgas.FOProjection

/-! Small integer arithmetic in the uniform index language. -/

namespace PlanarHgas.Circuits.FO

open BitWords FixedField Finset

variable {A B : Type} {Γ : Context A} {Δ : Context B} {O : Language}
  {x y : A → ℕ} {P Q R : A → Prop}

theorem Bare.ite [DecidablePred P] (hp : Bare O Γ P) (hq : Bare O Γ Q) (hr : Bare O Γ R) :
    Bare O Γ (fun a => if P a then Q a else R a) :=
  ((hp.and hq).or (hp.not.and hr)).congr (fun a => by by_cases h : P a <;> simp [h])

theorem Bare.const (O : Language) (Γ : Context A) (p : Prop) :
    Bare O Γ (fun _ => p) := (Form.const _ _ _).bare

theorem Value.congr (h : Value O Γ x) (he : ∀ a, x a = y a) : Value O Γ y :=
  (show x = y from funext he) ▸ h

theorem Value.ite [DecidablePred P] (hp : Bare O Γ P) (hx : Value O Γ x) (hy : Value O Γ y) :
    Value O Γ (fun a => if P a then x a else y a) := by
  have ⟨_,hb,he⟩ := hx.bound
  have ⟨_,hc,hf⟩ := hy.bound
  refine ⟨⟨_,hb.add hc,fun a => ?_⟩,?_⟩
  · have := he a
    have := hf a
    split <;> omega
  · exact ((hp.fst.and hx.graph).or (hp.not.fst.and hy.graph)).congr
      (fun a => by by_cases h : P a.1 <;> simp [h])

theorem Value.read (hx : Value O Γ x) :
    Bare O Γ (fun a => bitAt (Γ.input a) (x a) = true) :=
  hx.bind (P := fun a i => bitAt (Γ.input a) i = true) (.read .snd)

theorem Value.div (hx : Value O Γ x) (hy : Value O Γ y) : Value O Γ (fun a => x a / y a) := by
  have ⟨b,hb,he⟩ := hx.bound
  refine ⟨⟨b,hb,fun a => (Nat.div_le_self _ _).trans (he a)⟩,?_⟩
  apply (((hy.fst.eq (.const 0)).and (Value.snd.eq (.const 0))).or
    (((Value.snd.mul hy.fst).le hx.fst).and
      (hx.fst.lt ((Value.snd.add (.const 1)).mul hy.fst)))).congr
  rintro ⟨a,z⟩
  dsimp
  by_cases h : y a = 0
  · simp [h]
  rw [or_iff_right (by simp [h]),eq_comm]
  exact ⟨fun ⟨hl,hu⟩ => Nat.div_eq_of_lt_le hl hu,
    fun ht => ⟨ht ▸ Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)⟩⟩

theorem Value.mod (hx : Value O Γ x) (hy : Value O Γ y) : Value O Γ (fun a => x a % y a) := by
  apply (hx.sub (hy.mul (hx.div hy))).congr
  exact fun a => Nat.mod_eq_sub_mul_div.symm

private theorem replace_bound {f : A × ℕ → ℕ} (h : Term Γ.up f) (hx : Term Γ x) :
    ∃ g, Term Γ g ∧ ∀ a i, i ≤ x a → f (a,i) ≤ g a := by
  induction h with
  | var h =>
    rcases h with ⟨g,rfl⟩|he
    · exact ⟨g,.var g.property,fun _ _ _ => le_rfl⟩
    · rw [Set.mem_singleton_iff.mp he]
      exact ⟨x,hx,fun _ _ h => h⟩
  | const c => exact ⟨_,.const c,fun _ _ _ => le_rfl⟩
  | add _ _ ih ik =>
    obtain ⟨_,hp,he⟩ := ih
    obtain ⟨_,hq,hf⟩ := ik
    exact ⟨_,hp.add hq,fun a i hi => Nat.add_le_add (he a i hi) (hf a i hi)⟩
  | mul _ _ ih ik =>
    obtain ⟨_,hp,he⟩ := ih
    obtain ⟨_,hq,hf⟩ := ik
    exact ⟨_,hp.mul hq,fun a i hi => Nat.mul_le_mul (he a i hi) (hf a i hi)⟩

theorem Bare.atArg {p : A × ℕ → Prop} (hp : Bare O Γ.up p) (hx : Value O Γ x) :
    Bare O Γ (fun a => p (a,x a)) :=
  hx.bind (P := fun a i => p (a,i)) hp

theorem Value.atArg {f : A × ℕ → ℕ} (hf : Value O Γ.up f) (hx : Value O Γ x) :
    Value O Γ (fun a => f (a,x a)) := by
  have ⟨_,hb,he⟩ := hf.bound
  obtain ⟨_,hc,hk⟩ := hx.bound
  obtain ⟨_,hg,hh⟩ := replace_bound hb hc
  refine ⟨⟨_,hg,fun a => (he _).trans (hh a _ (hk a))⟩,?_⟩
  have hr : Ren Γ.up.up Γ.up.up (fun a => ((a.1.1,a.2),a.1.2)) :=
    (Ren.fst Γ).up.pair Name.snd.fst
  exact hx.fst.bind (P := fun a i => a.2 = f (a.1,i)) (hf.graph.ren hr)

theorem Value.slide {f : A × ℕ → ℕ} (hf : Value O Γ.up f) :
    Value O Γ.up.up (fun a => f (a.1.1,a.2)) := hf.ren (Ren.fst Γ).up

theorem Bare.slide {p : A × ℕ → Prop} (hp : Bare O Γ.up p) :
    Bare O Γ.up.up (fun a => p (a.1.1,a.2)) := hp.ren (Ren.fst Γ).up

theorem Value.power {b : A → ℕ} (hx : Value O Γ x) (hb : Term Γ b)
    (he : ∀ a, 2^(x a) ≤ b a) : Value O Γ (fun a => 2^(x a)) :=
  Value.by_bits hb he ((hx.fst.eq Value.snd).congr (by simp [Nat.testBit_two_pow]))

theorem sum_flat {M : Type} [AddCommMonoid M] (x y : ℕ) (f : ℕ → ℕ → M) :
    ∑ i ∈ range (x*y), f (i / y) (i % y) =
      ∑ i ∈ range x, ∑ j ∈ range y, f i j := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    congr 1
    apply sum_congr rfl
    intro i hi
    have ht := mem_range.mp hi
    rw [Nat.add_comm,Nat.mul_comm,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt ht,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]

end PlanarHgas.Circuits.FO
