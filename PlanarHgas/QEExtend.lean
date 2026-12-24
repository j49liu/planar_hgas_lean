import PlanarHgas.QEPiece
import Mathlib.Data.Complex.Basic

/-!
# Projecting finite tuples of parameters

The one-variable projection theorem implies projection for every finite
tuple of real or complex parameters. Reindexing a tuple and separating
real and imaginary coordinates only requires pullback of the original
sign tests. No constants beyond the original coefficient ring are needed.
-/

namespace PlanarHgas.QE

noncomputable section

variable {A B C X ι : Type} {R : Subring (A → ℝ)} {S : Subring (B → ℝ)}

/-- Adjoin one real coordinate to the parameter ring. -/
def extend (R : Subring (A → ℝ)) : Subring (A × ℝ → ℝ) :=
  Subring.closure (Set.range (fun p : R => fun a : A × ℝ => p.val a.1) ∪ {Prod.snd})

/-- One-variable existential projection over arbitrary parameter rings. -/
def Projects : Prop := ∀ {A : Type} {R : Subring (A → ℝ)} {P : A × ℝ → Prop},
  Disc (extend R) P → Disc R (fun a => ∃ x, P (a,x))

theorem extend_fst {g : A → ℝ} (hg : g ∈ R) :
    (fun a : A × ℝ => g a.1) ∈ extend R :=
  Subring.subset_closure (Or.inl ⟨⟨g,hg⟩,rfl⟩)

theorem extend_snd (R : Subring (A → ℝ)) : Prod.snd ∈ extend R :=
  Subring.subset_closure (Or.inr rfl)

/-- Pull back a whole tree when every test remains in the parameter ring. -/
theorem Piece.pullback {P : (A → C) → Prop} {Q : (B → C) → Prop} {f : A → C}
    (hf : Piece R P f) (g : B → A) (hg : ∀ p : R, (fun b => p.val (g b)) ∈ S)
    (hleaf : ∀ v, P v → Q (fun b => v (g b))) :
    Piece S Q (fun b => f (g b)) := by
  induction hf with
  | leaf h => exact .leaf (hleaf _ h)
  | branch p _ _ _ hl he hr => exact .branch ⟨_,hg p⟩ hl he hr

theorem Disc.pullback {f : A → C} (hf : Disc R f) (g : B → A)
    (hg : ∀ p : R, (fun b => p.val (g b)) ∈ S) : Disc S (fun b => f (g b)) := by
  apply Piece.pullback hf g hg
  rintro _ ⟨c,rfl⟩
  exact ⟨c,rfl⟩

theorem Disc.weaken {R' : Subring (A → ℝ)} {f : A → C} (hf : Disc R f) (h : R ≤ R') :
    Disc R' f := hf.pullback id (fun p => h p.property)

theorem Disc.fst {f : A → C} (hf : Disc R f) :
    Disc (extend R) (fun a => f a.1) := hf.pullback Prod.fst (fun p => extend_fst p.property)

/-- Adjoin a family of real-valued coordinate functions on a parameter space. -/
def extendBy (R : Subring (A → ℝ)) (c : ι → X → ℝ) : Subring (A × X → ℝ) :=
  Subring.closure (Set.range (fun p : R => fun a : A × X => p.val a.1) ∪
    Set.range (fun i => fun a : A × X => c i a.2))

theorem extendBy_fst (c : ι → X → ℝ) {g : A → ℝ} (hg : g ∈ R) :
    (fun a : A × X => g a.1) ∈ extendBy R c :=
  Subring.subset_closure (Or.inl ⟨⟨g,hg⟩,rfl⟩)

theorem extendBy_coord (R : Subring (A → ℝ)) (c : ι → X → ℝ) (i : ι) :
    (fun a : A × X => c i a.2) ∈ extendBy R c :=
  Subring.subset_closure (Or.inr ⟨i,rfl⟩)

theorem extendBy_pullback {c : ι → X → ℝ} (g : B → A × X)
    (ha : ∀ p : R, (fun b => p.val (g b).1) ∈ S)
    (hc : ∀ i, (fun b => c i (g b).2) ∈ S)
    (p : extendBy R c) : (fun b => p.val (g b)) ∈ S := by
  obtain ⟨q,hq⟩ := p
  change (fun b => q (g b)) ∈ S
  unfold extendBy at hq
  induction hq using Subring.closure_induction with
  | mem f hf =>
    rcases hf with ⟨p,rfl⟩ | ⟨i,rfl⟩
    · exact ha p
    · exact hc i
  | zero => exact S.zero_mem
  | one => exact S.one_mem
  | add _ _ _ _ h₁ h₂ => exact S.add_mem h₁ h₂
  | neg _ _ h => exact S.neg_mem h
  | mul _ _ _ _ h₁ h₂ => exact S.mul_mem h₁ h₂

def extendVec (R : Subring (A → ℝ)) (ι : Type) : Subring (A × (ι → ℝ) → ℝ) :=
  extendBy R (fun i (v : ι → ℝ) => v i)

theorem extendVec_fst (ι : Type) {g : A → ℝ} (hg : g ∈ R) :
    (fun a : A × (ι → ℝ) => g a.1) ∈ extendVec R ι := extendBy_fst _ hg

theorem extendVec_coord (R : Subring (A → ℝ)) (i : ι) :
    (fun a : A × (ι → ℝ) => a.2 i) ∈ extendVec R ι := extendBy_coord R _ i

theorem Projects.exists_fin (h : Projects) (n : ℕ) {P : A × (Fin n → ℝ) → Prop}
    (hp : Disc (extendVec R (Fin n)) P) : Disc R (fun a => ∃ x, P (a,x)) := by
  induction n with
  | zero =>
    have he : Disc R (fun a => P (a,0)) :=
      hp.pullback (fun a => (a,0)) (extendBy_pullback _ (fun p => p.property) (fun i => i.elim0))
    refine he.congr ?_
    intro a
    apply propext
    exact ⟨fun ha => ⟨0,ha⟩, fun ⟨v,hv⟩ => (Subsingleton.elim v 0 : v = 0) ▸ hv⟩
  | succ n ih =>
    let g : (A × (Fin n → ℝ)) × ℝ → A × (Fin (n+1) → ℝ) :=
      fun a => (a.1.1, Fin.cons a.2 a.1.2)
    have he : Disc (extend (extendVec R (Fin n))) (fun a => P (g a)) := by
      refine hp.pullback g (extendBy_pullback g
        (fun p => extend_fst (extendVec_fst _ p.property)) ?_)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [g] using extend_snd (extendVec R (Fin n))
      · simpa [g] using extend_fst (extendVec_coord R j)
    have hs := ih (h he)
    refine hs.congr ?_
    intro a
    apply propext
    constructor
    · rintro ⟨v,x,hv⟩
      exact ⟨Fin.cons x v,hv⟩
    · rintro ⟨v,hv⟩
      exact ⟨Fin.tail v,v 0,by simpa [g] using hv⟩

/-- Projection for a space parametrized by finitely many independent real coordinates. -/
theorem Projects.exists_coords (h : Projects) [Finite ι] {c : ι → X → ℝ}
    (r : (ι → ℝ) → X) (hr : Function.Surjective r) (hc : ∀ v i, c i (r v) = v i)
    {P : A × X → Prop} (hp : Disc (extendBy R c) P) :
    Disc R (fun a => ∃ x, P (a,x)) := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let g : A × (Fin n → ℝ) → A × X := fun a => (a.1, r (fun i => a.2 (e i)))
  have he : Disc (extendVec R (Fin n)) (fun a => P (g a)) := by
    refine hp.pullback g (extendBy_pullback g (fun p => extendVec_fst _ p.property) ?_)
    intro i
    simpa only [g,hc] using extendVec_coord R (e i)
  refine (h.exists_fin n he).congr ?_
  intro a
  apply propext
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨r (fun i => v (e i)), hv⟩
  · rintro ⟨x,hx⟩
    obtain ⟨v,rfl⟩ := hr x
    exact ⟨fun j => v (e.symm j),by simpa [g] using hx⟩

theorem Projects.exists_vec (h : Projects) [Finite ι] {P : A × (ι → ℝ) → Prop}
    (hp : Disc (extendVec R ι) P) : Disc R (fun a => ∃ x, P (a,x)) :=
  h.exists_coords (c := fun i (v : ι → ℝ) => v i) id Function.surjective_id
    (fun _ _ => rfl) hp

def complexCoord (j : Bool) (z : ℂ) : ℝ := if j then z.im else z.re

def extendComplex (R : Subring (A → ℝ)) : Subring (A × ℂ → ℝ) :=
  extendBy R complexCoord

theorem extendComplex_fst {g : A → ℝ} (hg : g ∈ R) :
    (fun a : A × ℂ => g a.1) ∈ extendComplex R := extendBy_fst _ hg

theorem extendComplex_re (R : Subring (A → ℝ)) :
    (fun a : A × ℂ => a.2.re) ∈ extendComplex R := extendBy_coord R complexCoord false

theorem extendComplex_im (R : Subring (A → ℝ)) :
    (fun a : A × ℂ => a.2.im) ∈ extendComplex R := extendBy_coord R complexCoord true

theorem Projects.exists_complex (h : Projects) {P : A × ℂ → Prop}
    (hp : Disc (extendComplex R) P) : Disc R (fun a => ∃ x, P (a,x)) := by
  refine h.exists_coords (c := complexCoord) (fun v => ⟨v false,v true⟩) ?_ ?_ hp
  · exact fun z => ⟨fun j => complexCoord j z, rfl⟩
  · intro v i; cases i <;> rfl

def complexVecCoord (i : ι × Bool) (v : ι → ℂ) : ℝ := complexCoord i.2 (v i.1)

def extendComplexVec (R : Subring (A → ℝ)) (ι : Type) : Subring (A × (ι → ℂ) → ℝ) :=
  extendBy R (complexVecCoord (ι := ι))

theorem extendComplexVec_fst (ι : Type) {g : A → ℝ} (hg : g ∈ R) :
    (fun a : A × (ι → ℂ) => g a.1) ∈ extendComplexVec R ι := extendBy_fst _ hg

theorem extendComplexVec_re (R : Subring (A → ℝ)) (i : ι) :
    (fun a : A × (ι → ℂ) => (a.2 i).re) ∈ extendComplexVec R ι :=
  extendBy_coord R complexVecCoord (i,false)

theorem extendComplexVec_im (R : Subring (A → ℝ)) (i : ι) :
    (fun a : A × (ι → ℂ) => (a.2 i).im) ∈ extendComplexVec R ι :=
  extendBy_coord R complexVecCoord (i,true)

theorem Projects.exists_complex_vec (h : Projects) [Finite ι] {P : A × (ι → ℂ) → Prop}
    (hp : Disc (extendComplexVec R ι) P) : Disc R (fun a => ∃ x, P (a,x)) := by
  refine h.exists_coords (c := complexVecCoord) (fun v i => ⟨v (i,false),v (i,true)⟩) ?_ ?_ hp
  · exact fun z => ⟨fun i => complexVecCoord i z, rfl⟩
  · rintro v ⟨i,j⟩; cases j <;> rfl

private theorem universal {T : Subring (A × X → ℝ)}
    (h : ∀ {Q : A × X → Prop}, Disc T Q → Disc R (fun a => ∃ x, Q (a,x)))
    {P : A × X → Prop} (hp : Disc T P) : Disc R (fun a => ∀ x, P (a,x)) := by
  classical
  exact ((h (hp.map Not)).map Not).congr (by intro a; simp)

theorem Projects.forall_real (h : Projects) {P : A × ℝ → Prop}
    (hp : Disc (extend R) P) : Disc R (fun a => ∀ x, P (a,x)) :=
  universal (fun hq => h hq) hp

theorem Projects.forall_vec (h : Projects) [Finite ι] {P : A × (ι → ℝ) → Prop}
    (hp : Disc (extendVec R ι) P) : Disc R (fun a => ∀ x, P (a,x)) :=
  universal (fun hq => h.exists_vec hq) hp

theorem Projects.forall_complex (h : Projects) {P : A × ℂ → Prop}
    (hp : Disc (extendComplex R) P) : Disc R (fun a => ∀ x, P (a,x)) :=
  universal (fun hq => h.exists_complex hq) hp

theorem Projects.forall_complex_vec (h : Projects) [Finite ι] {P : A × (ι → ℂ) → Prop}
    (hp : Disc (extendComplexVec R ι) P) : Disc R (fun a => ∀ x, P (a,x)) :=
  universal (fun hq => h.exists_complex_vec hq) hp

end
end PlanarHgas.QE
