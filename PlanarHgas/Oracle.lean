import PlanarHgas.BitClassification

/-! Polynomially many adaptive oracle queries. A round uses the current
configuration to compute a query, obtains a single answer and updates
the configuration. The clock allows padding after the decision. -/
namespace PlanarHgas.BitModel
open BitWords Polynomial

abbrev Language := Word → Prop

structure OracleProgram where
  start : Word → Word
  ask : Word → Word
  update : Word × Bool → Word
  finish : Word → Bool
  rounds : Word → ℕ
  start_fp : FP start
  ask_fp : FP ask
  update_fp : FP update
  finish_fp : FP finish
  clock : Small rounds

namespace OracleProgram

def advance (p : OracleProgram) (answer : Word → Bool) (s : Word) :=
  p.update (s,answer (p.ask s))

def config (p : OracleProgram) (answer : Word → Bool) (w : Word) (k : ℕ) :=
  (p.advance answer)^[k] (p.start w)

def output (p : OracleProgram) (answer : Word → Bool) (w : Word) :=
  p.finish (p.config answer w (p.rounds w))

def Bounded (p : OracleProgram) :=
  ∃ q : ℕ[X], ∀ answer w k, k ≤ p.rounds w →
    bits (p.config answer w k) ≤ q.eval (bits w)

theorem output_fp {p : OracleProgram} (hp : p.Bounded) {answer : Word → Bool}
    (ha : FP answer) : FP (p.output answer) := by
  obtain ⟨q,hq⟩ := hp
  obtain ⟨r,hr⟩ := p.clock.bound
  have h : FP (p.advance answer) := p.update_fp.comp (FP.id.pair (ha.comp p.ask_fp))
  exact p.finish_fp.comp (p.clock.fp.iterate p.start_fp (h.comp FP.id.snd)
    r q hr (hq answer))

end OracleProgram

def TuringReduces (P Q : Language) :=
  ∃ p : OracleProgram, p.Bounded ∧ ∀ answer : Word → Bool,
    (∀ w, answer w = true ↔ Q w) → ∀ w, p.output answer w = true ↔ P w

theorem TuringReduces.inP {P Q : Language} (h : TuringReduces P Q) (hq : RunsInP Q) :
    RunsInP P := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨a,ha,eq⟩ := hq
  exact ⟨_,OracleProgram.output_fp hp ha,e a eq⟩


theorem Reduces.turing {P Q : Language} (h : Reduces P Q) : TuringReduces P Q := by
  obtain ⟨f,hf,e⟩ := h
  let p : OracleProgram := {
    start := id
    ask := f
    update := fun t => [t.2]
    finish := fun w => w[0]?.getD false
    rounds := fun _ => 1
    start_fp := .id
    ask_fp := hf
    update_fp := FP.id.snd.cons (.const [])
    finish_fp := (FP.id.getElem? (.const 0)).getD (.const false)
    clock := .const 1 }
  refine ⟨p, ⟨X + C 2, ?_⟩, ?_⟩
  · intro a w k hk
    change k ≤ 1 at hk
    interval_cases k <;> simp [OracleProgram.config,OracleProgram.advance,p,bits_word]
  · intro a ha w
    change a (f w) = true ↔ P w
    exact (ha _).trans (e w).symm

def ClosedUnderReductions (C : Language → Prop) :=
  ∀ {P Q}, Reduces P Q → C Q → C P

def InNP (P : Language) :=
  ∃ (k : Word → ℕ) (v : Word × Word → Bool), Small k ∧ FP v ∧
    ∀ x, P x ↔ ∃ y : Word, y.length ≤ k x ∧ v (x,y) = true

theorem closedNP : ClosedUnderReductions InNP := by
  rintro P Q ⟨f,hf,e⟩ ⟨k,v,hk,hv,ev⟩
  exact ⟨_,_,hk.compFP hf,hv.comp ((hf.comp FP.id.fst).pair FP.id.snd),
    fun x => (e x).trans (ev _)⟩


def HardFor (C : Language → Prop) (Q : Language) :=
  ∀ P, C P → TuringReduces P Q

theorem barrier_upper {C : Language → Prop} (hc : ClosedUnderReductions C) (h : C hgas) :
    C algsum ∧ C ssr :=
  ⟨hc algsum_reduces_hgas h,hc ssr_reduces_hgas h⟩

theorem ssr_of_hgas_NP (h : InNP hgas) : InNP ssr :=
  (barrier_upper closedNP h).2

theorem ssr_of_hgas_P (h : RunsInP hgas) : RunsInP ssr :=
  ssr_reduces_hgas.inP h

theorem conditional_hls_inP {q : ℕ[X]} (hq : Separated q) : RunsInP hls :=
  hls_reduces_algsum.inP (conditional_inP hq)

theorem barrier_lower {C : Language → Prop} (hh : HardFor C hgas) {q : ℕ[X]}
    (hq : Separated q) : ∀ P, C P → RunsInP P :=
  fun P hP => (hh P hP).inP (separation_consequences hq).1

open DenseRat Subdivision in
theorem arbitrarily_close {C : Language → Prop} (hh : HardFor C hgas)
    (hne : ¬ ∀ P, C P → RunsInP P) : ∀ q : ℕ[X],
    ∃ (w : Word) (b : ℚ) (ts : List Summand) (x : ℝ),
      readAlg w = some (b,ts) ∧ (algInput b ts).hasValue x ∧
      0 < |x| ∧ |x| < 1 / (2:ℝ)^(q.eval w.length) :=
  not_separated.mp fun ⟨_,hq⟩ => hne (barrier_lower hh hq)

open Slp.Emit in
theorem posSLP_barrier (hh : TuringReduces posSLP hgas) (hne : ¬ RunsInP posSLP) :
    ¬ ∃ q, Separated q :=
  fun ⟨_,hq⟩ => hne (hh.inP (separation_consequences hq).1)

end PlanarHgas.BitModel
