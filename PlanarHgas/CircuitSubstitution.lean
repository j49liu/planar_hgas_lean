import PlanarHgas.ConstantDepth

/-! Substitute an entire circuit for each special gate. Children may
already depend on answers to earlier oracle calls. The size estimate
charges for repeated use of any child by the replacement. -/

namespace PlanarHgas.Circuits

open BitWords Polynomial FixedField

variable {G H : Type} {n m D E M : ℕ}

def replace (f : H → ∀ n, Circuit G n) : Circuit H n → Circuit G n
  | .const b => .const b
  | .input i => .input i
  | .neg c => .neg (replace f c)
  | .fan .all r cs => .fan .all r (fun i => replace f (cs i))
  | .fan .any r cs => .fan .any r (fun i => replace f (cs i))
  | .fan (.extra b) r cs => plug (fun i => replace f (cs i)) (f b r)

theorem eval_at {g : G → Language} {f : ∀ n, Circuit G n} {L : Language}
    (h : ∀ w : Word, eval g w (f w.length) = true ↔ L w) {w : Word} (hw : w.length = n) :
    eval g w (f n) = true ↔ L w := by
  subst n
  exact h w

theorem eval_replace {g : G → Language} {h : H → Language} {f : H → ∀ n, Circuit G n}
    (hc : ∀ b (w : Word), eval g w (f b w.length) = true ↔ h b w)
    (w : Word) (c : Circuit H n) : eval g w (replace f c) = eval h w c := by
  induction c with
  | const | input => rfl
  | neg c ih => simp only [replace,eval,ih]
  | fan op r cs ih =>
    cases op with
    | all | any => simp only [replace,eval,ih,Op.eval]
    | extra b =>
      rw [replace,eval_plug]
      apply Bool.eq_iff_iff.mpr
      simp only [ih,eval,Op.eval,decide_eq_true_eq]
      exact eval_at (hc b) List.length_ofFn

theorem Fits.replace {c : Circuit H n} {f : H → ∀ n, Circuit G n} {p : ℕ[X]}
    (hc : Fits M D c) (hf : ∀ b n, Fits (p.eval n) E (f b n)) :
    Fits (M + p.eval M) ((E+1)*D) (Circuits.replace f c) := by
  induction hc with
  | const => exact .const
  | input => exact .input
  | @neg d c _ ih =>
    rw [Circuits.replace,Nat.mul_succ]
    exact (Fits.neg ih).mono le_rfl (by omega)
  | @fan d op r cs hr _ ih =>
    rw [Nat.mul_succ]
    have hr' := hr.trans (Nat.le_add_right M (p.eval M))
    cases op with
    | all | any =>
      rw [Circuits.replace]
      exact (Fits.fan hr' ih).mono le_rfl (by omega)
    | extra b =>
      rw [Circuits.replace]
      have hs := (hf b r).mono ((poly_mono p hr).trans (Nat.le_add_left _ M)) le_rfl
      exact (hs.plug ih).mono le_rfl (by omega)

/-- Simulating majority suffices for every language computed by TC⁰. -/
theorem simulate {g : G → Language} (h : Computes g majority) {L : Language} (ht : TC0 L) :
    Computes g L := by
  obtain ⟨p,e,f,hf,he⟩ := h
  obtain ⟨q,d,c,hc,hl⟩ := ht
  let a := fun _ : Unit => f
  refine ⟨q+p.comp q,(e+1)*d,fun n => replace a (c n),fun n => ?_,fun w => ?_⟩
  · rw [eval_add,eval_comp]
    exact (hc n).replace (fun _ => hf)
  · exact (congrArg (· = true) (eval_replace (h := fun _ : Unit => majority)
      (f := a) (fun _ => he) w (c w.length))).to_iff.trans (hl w)

/-- All outputs use only constants, inputs, negation, AND and OR. -/
structure BitMap (f : Word → Word) where
  arity : ℕ → ℕ
  bound : ℕ[X]
  depth : ℕ
  bit : ∀ n, Fin (arity n) → Circuit Empty n
  length_le : ∀ n, arity n ≤ bound.eval n
  fits : ∀ n i, Fits (bound.eval n) depth (bit n i)
  correct : ∀ w : Word, List.ofFn (fun i => eval Empty.elim w (bit w.length i)) = f w

variable {f : Word → Word} {A : Language}

private def liftBit (G : Type) (c : Circuit Empty n) : Circuit G n :=
  replace (fun x : Empty => nomatch x) c

private theorem liftBit_fits {c : Circuit Empty n} (h : Fits M D c) :
    Fits M D (liftBit G c) := by
  have h' := h.replace (p := 0) (E := 0) (f := fun x : Empty => (nomatch x : ∀ n, Circuit G n))
    (fun x => nomatch x)
  simpa [liftBit] using h'

private def flipIf (b : Bool) (c : Circuit G n) := if b then Circuit.neg c else c

/-- Compose an AC⁰ map with a decision circuit, with an optional final
negation. The output length depends only on the original input length. -/
theorem BitMap.compose (a : BitMap f) {g : G → Language} (ha : Computes g A) (b : Bool) :
    Computes g (fun w => if b then ¬ A (f w) else A (f w)) := by
  obtain ⟨p,d,c,hc,he⟩ := ha
  let v := fun n i => liftBit G (a.bit n i)
  let body := fun n => plug (v n) (c (a.arity n))
  refine ⟨a.bound + p.comp a.bound,a.depth+d+1,
    fun n => flipIf b (body n),fun n => ?_,fun w => ?_⟩
  · rw [eval_add,eval_comp]
    have ht := (hc (a.arity n)).mono
      ((poly_mono p (a.length_le n)).trans (Nat.le_add_left _ (a.bound.eval n))) le_rfl
    have hu := ht.plug (a := v n) (fun i =>
      (liftBit_fits (a.fits n i)).mono (Nat.le_add_right _ _) le_rfl)
    cases b
    · exact hu.mono le_rfl (Nat.le_succ _)
    · exact .neg hu
  · have hv : List.ofFn (fun i => eval g w (v w.length i)) = f w := by
      rw [← a.correct w]
      apply congrArg List.ofFn
      funext i
      exact eval_replace (h := Empty.elim) (f := fun x : Empty => nomatch x)
        (fun x => nomatch x) w (a.bit w.length i)
    have hlen : (f w).length = a.arity w.length := by rw [← hv,List.length_ofFn]
    have hh : eval g w (body w.length) = true ↔ A (f w) := by
      unfold body
      rw [eval_plug,hv]
      exact eval_at he hlen
    cases b <;> simp [flipIf,eval,← hh]

def Implements (A : Language) (f : Word → Word) (flip : Bool) : Prop :=
  ∀ w, FixedField.majority w ↔ if flip then ¬ A (f w) else A (f w)

/-- An explicit one-query circuit for substitution into a majority port. -/
def BitMap.ask (a : BitMap f) (b : Bool) (n : ℕ) : Circuit Unit n :=
  flipIf b (.fan (.extra ()) (a.arity n) (fun i => liftBit Unit (a.bit n i)))

theorem BitMap.ask_fits (a : BitMap f) (b : Bool) (n : ℕ) :
    Fits (a.bound.eval n) (a.depth+2) (a.ask b n) := by
  have hu := Fits.fan (op := Op.extra ()) (a.length_le n) (fun i =>
    liftBit_fits (G := Unit) (a.fits n i))
  cases b
  · exact hu.mono le_rfl (Nat.le_succ _)
  · exact .neg hu

theorem BitMap.ask_eval (a : BitMap f) {b : Bool} (h : Implements A f b) (w : Word) :
    eval (fun _ : Unit => A) w (a.ask b w.length) = true ↔ majority w := by
  let g := fun _ : Unit => A
  have hv : List.ofFn (fun i => eval g w (liftBit Unit (a.bit w.length i))) = f w := by
    rw [← a.correct w]
    apply congrArg List.ofFn
    funext i
    exact eval_replace (h := Empty.elim) (f := fun x : Empty => nomatch x)
      (fun x => nomatch x) w (a.bit w.length i)
  unfold g at hv
  rw [h w]
  cases b <;> simp [ask,flipIf,eval,Op.eval,hv]

theorem BitMap.transfer (a : BitMap f) {b : Bool} (h : Implements A f b)
    {g : G → Language} (ha : Computes g A) : Computes g majority := by
  have he : majority = (fun w => if b then ¬ A (f w) else A (f w)) := funext fun w => propext (h w)
  rw [he]
  exact a.compose ha b

theorem BitMap.hard (a : BitMap f) {b : Bool} (h : Implements A f b) : TC0Hard A :=
  fun _ ht => simulate (g := fun _ : Unit => A)
    ⟨a.bound,a.depth+2,a.ask b,a.ask_fits b,a.ask_eval h⟩ ht

theorem BitMap.lower (a : BitMap f) {b : Bool} (h : Implements A f b)
    (hm : ¬ AC0 majority) : ¬ AC0 A := fun ha => hm (a.transfer h ha)

end PlanarHgas.Circuits
