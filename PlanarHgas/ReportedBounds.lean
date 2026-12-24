import PlanarHgas.DClassification
import PlanarHgas.Oracle

/-! Conditional transfers in Remark 6.11. Neither reported inclusion
is assumed by any part of the three-level sign proof. -/
namespace PlanarHgas.BitModel
open BitWords Slp.Emit

variable {P Q R : Language}

theorem TuringReduces.timeWith (h : TuringReduces P Q) : TimeWith Q P := by
  classical
  obtain ⟨p,⟨q,hq⟩,e⟩ := h
  let a (w : Word) := decide (Q w)
  have ha (w) : a w = true ↔ Q w := by simp [a]
  have adv : Relative a (p.advance a) :=
    (Relative.fp p.update_fp).comp ((Relative.fp FP.id).pair (Relative.query.pre p.ask_fp))
  exact ⟨a,p.output a,ha,(Relative.iterate p.clock (.fp p.start_fp)
    (adv.pre FP.id.snd) q (hq a)).post p.finish_fp,e a ha⟩

theorem TimeWith.reduces (h : TimeWith R Q) (hr : Reduces P Q) : TimeWith R P := by
  obtain ⟨a,f,h₁,h₂,h₃⟩ := h
  obtain ⟨u,hu,e⟩ := hr
  exact ⟨a,_,h₁,h₂.pre hu,fun w => (h₃ _).trans (e w).symm⟩

theorem TimeWith.eliminate (h : TimeWith Q P) (hq : RunsInP Q) : RunsInP P := by
  obtain ⟨a,f,h₁,h₂,h₃⟩ := h
  obtain ⟨b,hb,eb⟩ := hq
  have he : b = a := funext fun w => Bool.eq_iff_iff.mpr ((eb w).trans (h₁ w).symm)
  subst b
  exact ⟨f,h₂.eliminate hb,h₃⟩

def BPPwithPP (P : Language) :=
  ∃ (a : Word → Bool) (k : Word → ℕ) (g : Word × ℕ → Bool),
    OracleLevel 1 a ∧ Small k ∧ Relative a g ∧ ∀ x,
      let good := votes (2^(k x)) (fun i => g (x,i) = true)
      (P x → 2 * 2^(k x) ≤ 3 * good) ∧ (¬ P x → 3 * good ≤ 2^(k x))

def NPwithPP (P : Language) :=
  ∃ (a : Word → Bool) (k : Word → ℕ) (v : Word × Word → Bool),
    OracleLevel 1 a ∧ Small k ∧ Relative a v ∧
    ∀ x, P x ↔ ∃ y : Word, y.length ≤ k x ∧ v (x,y) = true

def StrongSignBound (P : Language) :=
  BPPwithPP P ∧ ∃ L, NPwithPP L ∧ TimeWith L P

theorem BPPwithPP.reduces (h : BPPwithPP Q) (hr : Reduces P Q) : BPPwithPP P := by
  obtain ⟨a,k,g,ha,hk,hg,e⟩ := h
  obtain ⟨u,hu,eq⟩ := hr
  refine ⟨a,_,_,ha,hk.compFP hu,hg.pre ((hu.comp FP.id.fst).pair FP.id.snd),fun x => ?_⟩
  rw [eq]
  exact e _

theorem StrongSignBound.reduces (h : StrongSignBound Q) (hr : Reduces P Q) :
    StrongSignBound P := by
  obtain ⟨hb,L,hL,hq⟩ := h
  exact ⟨hb.reduces hr,L,hL,hq.reduces hr⟩

theorem stronger_if_reported (h : StrongSignBound posSLP) :
    StrongSignBound hgas ∧ StrongSignBound intsign :=
  ⟨h.reduces hgas_reduces_posSLP,h.reduces intsign_reduces_posSLP⟩


theorem CountingHierarchy.reduces (h : CountingHierarchy Q) (hr : Reduces P Q) :
    CountingHierarchy P := by
  obtain ⟨d,a,ha,e⟩ := h
  have hq : TimeAt d Q := ⟨a,⟨a,ha,.query⟩,e⟩
  exact (hr.timeWith.simulate hq).counting

theorem counting_via_real_sentences (h : CountingHierarchy RealCertificate.accepts) :
    CountingHierarchy hgas ∧ CountingHierarchy (fun w => ¬hgas w) :=
  ⟨h.reduces hgas_real.1,h.reduces hgas_real.2⟩

theorem oracle_barrier {C : Language → Prop}
    (hh : ∀ P, C P → TimeWith hgas P) {q : Polynomial ℕ} (hq : Separated q) :
    ∀ P, C P → RunsInP P :=
  fun P hP => (hh P hP).eliminate (separation_consequences hq).1

end PlanarHgas.BitModel
