import PlanarHgas.CircuitExpansion
import PlanarHgas.QEPiece

/-! Closure of the threshold circuit model under finite Boolean
combinations and decision trees of polynomial signs. -/

namespace PlanarHgas.Circuits

open BitWords FixedField Arithmetic Polynomial

variable {p q r : Language}

theorem TC0.congr (h : TC0 p) (he : ∀ w, p w ↔ q w) : TC0 q :=
  (show p = q from funext fun w => propext (he w)) ▸ h

theorem TC0.length (P : ℕ → Prop) : TC0 (fun w => P w.length) := by
  classical
  exact ⟨0,0,fun n => .const (decide (P n)),fun n => .const,fun w => by simp [eval]⟩

theorem TC0.const (P : Prop) : TC0 (fun _ => P) := TC0.length (fun _ => P)

theorem TC0.not (hp : TC0 p) : TC0 (fun w => ¬ p w) := by
  obtain ⟨a,d,f,hf,he⟩ := hp
  exact ⟨a,d+1,fun n => .neg (f n),fun n => .neg (hf n),fun w => by simp [← he w,eval]⟩

theorem TC0.and (hp : TC0 p) (hq : TC0 q) : TC0 (fun w => p w ∧ q w) := by
  obtain ⟨a,d,f,hf,he⟩ := hp
  obtain ⟨b,e,g,hg,he'⟩ := hq
  refine ⟨a+b+C 2,d+e+1,fun n => .fan .all 2 (Arithmetic.pair (f n) (g n)),fun n => ?_,?_⟩
  · simp only [eval_add,eval_C]
    exact .fan (by omega) (pair_fits ((hf n).mono (by omega) (by omega))
      ((hg n).mono (by omega) (by omega)))
  · intro w
    simp only [← he w,← he' w]
    simp [eval,Op.eval,Arithmetic.pair,Fin.forall_fin_two]

theorem TC0.or (hp : TC0 p) (hq : TC0 q) : TC0 (fun w => p w ∨ q w) :=
  (hp.not.and hq.not).not.congr (fun _ => by tauto)

theorem TC0.ite [DecidablePred p] (hp : TC0 p) (hq : TC0 q) (hr : TC0 r) :
    TC0 (fun w => if p w then q w else r w) :=
  ((hp.and hq).or (hp.not.and hr)).congr (fun w => by by_cases h : p w <;> simp [h])

theorem TC0.all {ι : Type} [Finite ι] {P : ι → Language} (h : ∀ i, TC0 (P i)) :
    TC0 (fun w => ∀ i, P i w) := by
  classical
  letI := Fintype.ofFinite ι
  have hs (s : Finset ι) : TC0 (fun w => ∀ i ∈ s, P i w) := by
    induction s using Finset.induction_on with
    | empty => simpa using TC0.const True
    | insert i s hi ih => simpa using (h i).and ih
  simpa using hs Finset.univ

/-- The ring contains a single family of numerical inputs. Polynomial
size does not require a common depth bound for every element of the
ring, since each particular decision tree makes only finitely many tests. -/
theorem disc_tc0 {R : Subring (Word → ℝ)} (hr : R ≤ expandedRing)
    (h : QE.Disc R p) : TC0 p := by
  induction h with
  | leaf h =>
    obtain ⟨c,rfl⟩ := h
    exact .const c
  | branch f _ _ _ hl he hu =>
    have hf : Expanded f.val := hr f.property
    have hneg : TC0 (fun w => f.val w < 0) := hf.neg.positive.congr (by simp)
    exact hneg.ite hl (hf.positive.ite hu he)

end PlanarHgas.Circuits
