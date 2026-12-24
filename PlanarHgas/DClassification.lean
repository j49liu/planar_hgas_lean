import PlanarHgas.DSign
import PlanarHgas.SpaceOracle

/-! The inclusions in Corollary 6.9 with an explicit number of PP
levels. The underlying oracle is a single language on binary words. -/
namespace PlanarHgas.BitModel
open BitWords Slp.Emit

def TimeWith (Q P : Word → Prop) :=
  ∃ (a f : Word → Bool), (∀ w, a w = true ↔ Q w) ∧ Relative a f ∧ ∀ w, f w = true ↔ P w

def TimeAt (d : ℕ) (P : Word → Prop) :=
  ∃ f : Word → Bool, OracleTime d f ∧ ∀ w, f w = true ↔ P w

def CountingHierarchy (P : Word → Prop) :=
  ∃ (d : ℕ) (f : Word → Bool), OracleLevel d f ∧ ∀ w, f w = true ↔ P w

variable {P Q : Word → Prop} {d : ℕ}

theorem Reduces.timeWith (h : Reduces P Q) : TimeWith Q P := by
  classical
  obtain ⟨u,hu,e⟩ := h
  exact ⟨fun w => decide (Q w),_,by simp,Relative.query.pre hu,by simp [e]⟩

theorem TimeWith.simulate (h : TimeWith Q P) (hq : TimeAt d Q) : TimeAt d P := by
  obtain ⟨a,f,ha,hf,he⟩ := h
  obtain ⟨b,⟨o,ho,hb⟩,e⟩ := hq
  have eq : b = a := funext fun w => Bool.eq_iff_iff.mpr ((e w).trans (ha w).symm)
  subst b
  exact ⟨_,⟨_,ho,hf.simulate hb⟩,he⟩

theorem TimeAt.counting (h : TimeAt d P) : CountingHierarchy P := by
  obtain ⟨f,⟨o,ho,hf⟩,he⟩ := h
  refine ⟨d+1,f,OracleLevel.succ ho (.const 0) (hf.pre FP.id.fst) ?_,he⟩
  intro w
  cases h : f w <;> simp [votes,h]

theorem CountingHierarchy.pspace (h : CountingHierarchy P) : Stack.Graph.PSPACE P := by
  obtain ⟨d,f,hf,he⟩ := h
  have h : OracleTime d f := ⟨f,hf,.query⟩
  exact h.pspace_of_iff he

theorem posSLP_three : TimeAt 3 posSLP := by
  obtain ⟨f,h,e⟩ := CHR.sign_three
  exact ⟨_,h.oracle,e⟩

theorem counting_chain :
    (TimeWith posSLP hgas ∧ TimeWith posSLP intsign) ∧
    (∀ L, TimeWith posSLP L → TimeAt 3 L) ∧
    (∀ L, TimeAt 3 L → CountingHierarchy L) ∧
    (∀ L, CountingHierarchy L → Stack.Graph.PSPACE L) :=
  ⟨⟨hgas_reduces_posSLP.timeWith,intsign_reduces_posSLP.timeWith⟩,
    fun _ h => h.simulate posSLP_three,fun _ h => h.counting,fun _ h => h.pspace⟩

theorem hgas_three : TimeAt 3 hgas :=
  hgas_reduces_posSLP.timeWith.simulate posSLP_three

theorem intsign_three : TimeAt 3 intsign :=
  intsign_reduces_posSLP.timeWith.simulate posSLP_three

theorem algsum_three : TimeAt 3 algsum :=
  algsum_reduces_posSLP.timeWith.simulate posSLP_three

theorem ssr_three : TimeAt 3 ssr :=
  ssr_reduces_posSLP.timeWith.simulate posSLP_three

theorem qhgas_three : TimeAt 3 qhgas :=
  qhgas_reduces_posSLP.timeWith.simulate posSLP_three

theorem hls_three : TimeAt 3 hls :=
  hls_reduces_posSLP.timeWith.simulate posSLP_three

end PlanarHgas.BitModel
