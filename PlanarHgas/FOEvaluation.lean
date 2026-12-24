import PlanarHgas.FOClassification
import PlanarHgas.FOQuasi
import PlanarHgas.FOScan
import PlanarHgas.FPReverseTaylor
import PlanarHgas.FPLogic

/-! Evaluate a bounded formula on an ordinary binary input. Each
quantifier and each oracle call uses an explicit list of polynomial
length. We clamp new variables at their bounds so the induction gives
polynomial cost on every input to the nested formula. -/

namespace PlanarHgas.Circuits.FO
open BitWords FixedField BitModel Polynomial

variable {A B : Type} [Width B] {Γ : Context A} {r : B → A}
  {O L : Language}

private structure Environment (Γ : Context A) (r : B → A) : Prop where
  input : FP (fun b => Γ.input (r b))
  indices : ∀ f ∈ Γ.vars, BitModel.Small (fun b => f (r b))

private theorem Environment.term (h : Environment Γ r) {f : A → ℕ} (hf : Term Γ f) :
    BitModel.Small (fun b => f (r b)) := by
  induction hf with
  | var h' => exact h.indices _ h'
  | const n => exact .const n
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

private theorem Environment.extend (h : Environment Γ r) {f : A → ℕ} (hf : Term Γ f) :
    Environment Γ.up (fun t : B × ℕ => (r t.1,min t.2 (f (r t.1)))) := by
  refine ⟨h.input.comp FP.id.fst,?_⟩
  rintro _ (⟨g,rfl⟩|he)
  · exact (h.indices _ g.property).compFP FP.id.fst
  · rw [Set.mem_singleton_iff.mp he]
    exact BitModel.Small.cap FP.id.snd ((h.term hf).compFP FP.id.fst)

private theorem evaluate [HasFuel B] (h : Environment Γ r) (ho : RunsInP O)
    {p : A → Prop} (hp : Form O Γ p) :
    ∃ v : B → Bool, FP v ∧ ∀ b, v b = true ↔ p (r b) := by
  induction hp generalizing B with
  | eq hf hg => exact ⟨_,(h.term hf).fp.neq (h.term hg).fp,by simp⟩
  | lt hf hg => exact ⟨_,(h.term hf).fp.nlt (h.term hg).fp,by simp⟩
  | @bit A Γ f g hf hg =>
    have hu := ((FP.natWord.comp (h.term hf).fp).getElem? (h.term hg).fp).getD (.const false)
    refine ⟨_,hu,fun b => ?_⟩
    change bitAt (natWord (f (r b))) (g (r b)) = true ↔ _
    rw [Serial.magnitude_bit,magnitude_natWord]
  | read hf => exact ⟨_,(h.input.getElem? (h.term hf).fp).getD (.const false),fun _ => Iff.rfl⟩
  | not _ ih =>
    obtain ⟨v,hv,he⟩ := ih h
    exact ⟨_,hv.not,by simp [← he]⟩
  | and _ _ ih ik =>
    obtain ⟨v,hv,he⟩ := ih h
    obtain ⟨u,hu,hu'⟩ := ik h
    exact ⟨_,hv.and hu,by simp [he,hu']⟩
  | @ex A Γ f p hf _ ih =>
    obtain ⟨v,hv,he⟩ := ih (h.extend hf)
    refine ⟨_,((h.term hf).add (.const 1)).rangeList.anyWith hv,fun b => ?_⟩
    simp only [List.any_eq_true,List.mem_range,Nat.lt_succ_iff,he]
    exact exists_congr (fun i => and_congr_right (fun hi => by rw [min_eq_left hi]))
  | @oracle A Γ w hw _ ih =>
    obtain ⟨v,hv,he⟩ := ih (h.extend hw)
    obtain ⟨f,hf,ef⟩ := ho
    obtain ⟨p,hp⟩ := (h.term hw).bound
    have ht : FP (fun b => w (r b)) := by
      apply ((h.term hw).fp.ofFn hv p hp).congr
      intro b
      refine Eq.trans ?_ (input_word _)
      apply congrArg List.ofFn
      funext i
      apply Bool.eq_iff_iff.mpr
      simpa only [min_eq_left i.isLt.le] using he (b,i.val)
    exact ⟨_,hf.comp ht,fun b => ef _⟩

theorem Decides.inP_of_oracle (h : Decides O L) (ho : RunsInP O) : RunsInP L := by
  have hr : Environment root id := by
    refine ⟨FP.id,?_⟩
    rintro _ (rfl : _ = List.length)
    exact ⟨FP.id.length,X,fun w => by rw [eval_X]; exact length_le w⟩
  exact evaluate hr ho (Bare.form (root_tuples_iff.mp (decides_iff.mp h)))

theorem majority_inP : RunsInP majority := by
  have hc : FP (fun w : Word => w.count true) := by
    apply (FP.id.filter (A := Bool)).length.congr
    intro w
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [ih]
  exact ⟨_,((FP.const 0).nlt FP.id.length).and
    (FP.id.length.nle ((FP.const 2).nmul hc)),by simp [majority]⟩

theorem Decides.inP (h : Decides majority L) : RunsInP L :=
  h.inP_of_oracle majority_inP

theorem gas_inP (d : ℕ) : RunsInP (FixedField.hgas d) := (gas_uniform d).inP

theorem hls_inP (d : ℕ) : RunsInP (FixedField.hls d) := (hls_uniform d).inP

theorem centre_inP (d : ℕ) : RunsInP (FixedField.centre d) := (centre_uniform d).inP

theorem qhgas_inP (p q δ : ℕ) : RunsInP (FixedQuasi.qhgas p q δ) :=
  (qhgas_uniform p q δ).inP

end PlanarHgas.Circuits.FO
