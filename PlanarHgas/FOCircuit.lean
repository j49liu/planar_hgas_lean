import PlanarHgas.FOHardness

/-! Compilation of first-order families. Quantifier bounds are evaluated
before the input bits are supplied. The proof charges all copies of a
subformula and both the depth and fan-in of each oracle occurrence. -/

namespace PlanarHgas.Circuits.FO

open FixedField BitWords Polynomial

variable {A : Type} {Γ : Context A} {f g : A → ℕ} {O : Language}
  {n m : ℕ} {u : Word → A} {P : A → Prop}

structure Fixed (Γ : Context A) (n m : ℕ) (u : Word → A) : Prop where
  input : ∀ w : Word, w.length = n → Γ.input (u w) = w
  vars : ∀ f ∈ Γ.vars, ∃ k ≤ m, ∀ w : Word, w.length = n → f (u w) = k

theorem Fixed.pair (h : Fixed Γ n m u) {i b : ℕ} (hi : i ≤ b) :
    Fixed Γ.up n (m+b) (fun w => (u w,i)) := by
  refine ⟨h.input,?_⟩
  rintro f (⟨g,rfl⟩|hf)
  · obtain ⟨k,hk,he⟩ := h.vars g g.property
    exact ⟨k,by omega,he⟩
  · rw [Set.mem_singleton_iff.mp hf]
    exact ⟨i,by omega,fun _ _ => rfl⟩

theorem Term.bound (h : Term Γ f) :
    ∃ p : ℕ[X], ∀ {n m : ℕ} {u : Word → A}, Fixed Γ n m u →
      ∃ k ≤ p.eval m, ∀ w : Word, w.length = n → f (u w) = k := by
  induction h with
  | var h =>
    refine ⟨X,fun hu => ?_⟩
    rw [eval_X]
    exact hu.vars _ h
  | const c => exact ⟨C c,fun _ => ⟨c,by simp,fun _ _ => rfl⟩⟩
  | add _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    refine ⟨p+q,fun hu => ?_⟩
    obtain ⟨j,hj,he⟩ := hp hu
    obtain ⟨k,hk,he'⟩ := hq hu
    exact ⟨j+k,by rw [eval_add]; exact Nat.add_le_add hj hk,
      fun w hw => congrArg₂ (· + ·) (he w hw) (he' w hw)⟩
  | mul _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    refine ⟨p*q,fun hu => ?_⟩
    obtain ⟨j,hj,he⟩ := hp hu
    obtain ⟨k,hk,he'⟩ := hq hu
    exact ⟨j*k,by rw [eval_mul]; exact Nat.mul_le_mul hj hk,
      fun w hw => congrArg₂ (· * ·) (he w hw) (he' w hw)⟩

def Realizable (O : Language) (Γ : Context A) (P : A → Prop) : Prop :=
  ∃ (p : ℕ[X]) (d : ℕ), ∀ {n m : ℕ} {u : Word → A}, Fixed Γ n m u →
    ∃ c : Circuit Unit n, Fits (p.eval m) d c ∧
      ∀ w : Word, w.length = n → (Circuits.eval (fun _ => O) w c = true ↔ P (u w))

private theorem atom (hf : Term Γ f) (hg : Term Γ g) (R : ℕ → ℕ → Prop) :
    Realizable O Γ (fun a => R (f a) (g a)) := by
  classical
  obtain ⟨_,hf'⟩ := hf.bound
  obtain ⟨_,hg'⟩ := hg.bound
  refine ⟨0,0,fun hu => ?_⟩
  obtain ⟨j,_,he⟩ := hf' hu
  obtain ⟨k,_,hk⟩ := hg' hu
  exact ⟨.const (decide (R j k)),.const,fun w hw => by simp [Circuits.eval,he w hw,hk w hw]⟩

theorem Form.realizable (h : Form O Γ P) : Realizable O Γ P := by
  induction h with
  | eq h k => exact atom h k (· = ·)
  | lt h k => exact atom h k (· < ·)
  | bit h k => exact atom h k (fun x y => x.testBit y = true)
  | read h =>
    obtain ⟨_,hf⟩ := h.bound
    refine ⟨0,0,fun {n _ _} hu => ?_⟩
    obtain ⟨k,_,he⟩ := hf hu
    by_cases hk : k < n
    · exact ⟨.input ⟨k,hk⟩,.input,fun w hw => by simp [Circuits.eval,he w hw,hu.input w hw]⟩
    · refine ⟨.const false,.const,fun w hw => ?_⟩
      simp [Circuits.eval,he w hw,hu.input w hw,bitAt,List.getElem?_eq_none (show w.length ≤ k by omega)]
  | not _ ih =>
    obtain ⟨p,d,hp⟩ := ih
    refine ⟨p,d+1,fun hu => ?_⟩
    obtain ⟨c,hc,he⟩ := hp hu
    exact ⟨.neg c,.neg hc,fun w hw => by simp [Circuits.eval,← he w hw]⟩
  | and _ _ ih ik =>
    obtain ⟨p,d,hp⟩ := ih
    obtain ⟨q,e,hq⟩ := ik
    refine ⟨p+q+C 2,d+e+1,fun hu => ?_⟩
    obtain ⟨c,hc,he⟩ := hp hu
    obtain ⟨b,hb,ha⟩ := hq hu
    refine ⟨.fan .all 2 (fun i => if i.val = 0 then c else b),.fan (by simp) ?_,?_⟩
    · intro i
      split
      · exact hc.mono (by simp only [eval_add,eval_C]; omega) (by omega)
      · exact hb.mono (by simp only [eval_add,eval_C]; omega) (by omega)
    · intro w hw
      simp [Circuits.eval,Op.eval,Fin.forall_fin_two,he w hw,ha w hw]
  | ex h _ ih =>
    obtain ⟨p,hp⟩ := h.bound
    obtain ⟨q,d,hq⟩ := ih
    refine ⟨p+1+q.comp (X+p),d+1,fun {n m u} hu => ?_⟩
    obtain ⟨k,hk,he⟩ := hp hu
    choose cs hc hs using fun i : Fin (k+1) => hq (hu.pair
      (show i.val ≤ p.eval m by omega))
    simp only [eval_add,eval_one,eval_comp,eval_X]
    refine ⟨.fan .any (k+1) cs,.fan (by omega) (fun i => (hc i).mono (by omega) le_rfl),?_⟩
    intro w hw
    simp only [Circuits.eval,Op.eval,decide_eq_true_eq,he w hw]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i.val,by omega,(hs i w hw).mp hi⟩
    · rintro ⟨j,hj,hj'⟩
      exact ⟨⟨j,by omega⟩,(hs _ w hw).mpr hj'⟩
  | @oracle A Γ v h _ ih =>
    obtain ⟨p,hp⟩ := h.bound
    obtain ⟨q,d,hq⟩ := ih
    refine ⟨p+q.comp (X+p),d+1,fun {n m u} hu => ?_⟩
    obtain ⟨k,hk,he⟩ := hp hu
    choose cs hc hs using fun i : Fin k => hq (hu.pair
      (show i.val ≤ p.eval m by omega))
    simp only [eval_add,eval_comp,eval_X]
    refine ⟨.fan (.extra ()) k cs,.fan (by omega) (fun i => (hc i).mono (by omega) le_rfl),?_⟩
    intro w hw
    have hv : List.ofFn (fun i => Circuits.eval (fun _ => O) w (cs i)) = v (u w) := by
      apply List.ext_getElem
      · simp [he w hw]
      intro i hi hj
      simp only [List.getElem_ofFn]
      exact Bool.eq_iff_iff.mpr (by simpa [bitAt,hj] using hs ⟨i,by simpa using hi⟩ w hw)
    simp only [Circuits.eval,Op.eval,decide_eq_true_eq,hv]

theorem Uniform.computes {L : Language} (h : Uniform O L) : OracleAC0 O L := by
  obtain ⟨p,d,hp⟩ := Form.realizable h
  have hr (n : ℕ) : Fixed root n n id := by
    refine ⟨fun _ _ => rfl,?_⟩
    rintro _ (rfl : _ = List.length)
    exact ⟨n,le_rfl,fun _ hw => hw⟩
  choose cs hc he using fun n => hp (hr n)
  exact ⟨p,d,cs,hc,fun w => he _ w rfl⟩

end PlanarHgas.Circuits.FO
