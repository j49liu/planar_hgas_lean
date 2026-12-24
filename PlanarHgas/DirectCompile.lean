import PlanarHgas.DirectProgram

/-! Compile relative formulas directly into bounded trees. Only
connection facts require calls to the source procedure. -/

namespace PlanarHgas.Circuits.FO.Relative
open FixedField BitWords Serial Polynomial

variable {A : Type} {Γ : Context A} {F : Facts} {O : Language}
  {R : A → Request → Prop} {D : Family A} {P : A → Prop}
  {a b : A} {k t : ℕ}

private def same (Γ : Context A) (a b : A) := ∀ f ∈ Γ.vars, f a = f b

private theorem same.name (h : same Γ a b) {f} (hf : Name Γ f) : f a = f b := by
  cases hf with
  | var h' => exact h _ h'
  | const _ => rfl

private theorem same.up (h : same Γ a b) (i : ℕ) : same Γ.up (a,i) (b,i) := by
  rintro _ (⟨f,rfl⟩|he)
  · exact h _ f.property
  · rw [Set.mem_singleton_iff.mp he]

private theorem register (h : Indexed Γ R) {f} (hf : Name Γ f) :
    ∃ x : Register, ∀ a q, R a q → x.value q = f a := by
  cases hf with
  | var hf => exact h _ hf
  | const c => exact ⟨.constant c,fun _ _ _ => rfl⟩

private def next (R : A → Request → Prop) (t : ℕ) (a : A × ℕ) (q : Request) :=
  R a.1 q ∧ a.2 = (Register.port t).value q

private theorem indexed_up (h : Indexed Γ R) (t : ℕ) : Indexed Γ.up (next R t) := by
  rintro _ (⟨f,rfl⟩|he)
  · obtain ⟨x,hx⟩ := h _ f.property
    exact ⟨x,fun a q hr => hx a.1 q hr.1⟩
  · rw [Set.mem_singleton_iff.mp he]
    exact ⟨.port t,fun a q hr => hr.2.symm⟩

private def Check (F : Facts) (D : Family A) (R : A → Request → Prop) (t : ℕ) :=
  ∃ p : Code, ∀ a q, R a q → (p.accepts F q ↔ describes q t (D a q.n))

private theorem fan {f : A → ℕ → ℕ} {D : Family (A × ℕ)} (op : Op Unit)
    (r : Register) (hr : ∀ a q, R a q → r.value q = f a q.n)
    (h : Check F D (next R t) (t+1)) :
    Check F (fun a n => .fan op (f a n) (fun i => D (a,i.val) n)) R t := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.choose (.test (.atEnd t)) (.test (.ask (kindOf op) r))
    (.and (.test (.lt (.port t) r)) p),fun a q h => ?_⟩
  have ht := hp (a,(Register.port t).value q) q ⟨h,rfl⟩
  simp only [Code.accepts_choose,Code.accepts,Program.accepts_ask,Program.accepts,
    ht,hr a q h,describes]
  by_cases he : q.path.length ≤ t
  · simp [he]
  by_cases hl : (Register.port t).value q < f a q.n <;> simp [he,hl]

private noncomputable def poly (k : ℕ) : ℕ[X] := ((X+X+1)*C 2)^k

private theorem cap_le (w : Word) (k : ℕ) : capacity w k ≤ (poly k).eval w.length := by
  simpa [poly] using capacity_le w k

private def Compiled (F : Facts) (O : Language) (Γ : Context A) (P : A → Prop)
    (R : A → Request → Prop) (k t : ℕ) :=
  ∃ (D : Family A) (p : ℕ[X]) (d : ℕ), Check F D R t ∧
    ∀ a b, same Γ a b → Scoped Γ k b →
      Fits (p.eval (Γ.input b).length) d (D a (Γ.input b).length) ∧
        (Circuits.eval (fun _ => O) (Γ.input b) (D a (Γ.input b).length) = true ↔ P b)

private theorem compile (h : Test F O Γ P) (k t : ℕ) (hr : Indexed Γ R) :
    Compiled F O Γ P R k t := by
  classical
  induction h generalizing k t with
  | base h =>
    obtain ⟨_,hQ,e⟩ := h.tuples k
    obtain ⟨D,hD,hE⟩ := hQ.schema
    obtain ⟨p,d,hp⟩ := hD.bound k
    obtain ⟨u,hu⟩ := Serial.compile hD t hr
    refine ⟨D,p,d,⟨.test u,hu⟩,fun a b he hs => ?_⟩
    rw [hD.independent a b he]
    exact ⟨hp b hs,(hE b).trans (e b hs)⟩
  | @ask A Γ n i j l tag hn hi hj hl =>
    obtain ⟨u,hu⟩ := register hr hn
    obtain ⟨v,hv⟩ := register hr hi
    obtain ⟨x,hx⟩ := register hr hj
    obtain ⟨y,hy⟩ := register hr hl
    let f a := decide (F tag (n a) (i a) (j a) (l a))
    refine ⟨fun a _ => .const (f a),0,0,?_,fun a b he _ => ⟨.const,?_⟩⟩
    · refine ⟨.and (.test (.atEnd t)) (.choose (.call tag u v x y)
        (.test (.ask .fixed (.constant 1))) (.test (.ask .fixed (.constant 0)))),fun a q h => ?_⟩
      simp only [Code.accepts,Code.accepts_choose,Program.accepts,Program.accepts_ask,describes,
        hu a q h,hv a q h,hx a q h,hy a q h]
      by_cases h : F tag (n a) (i a) (j a) (l a) <;> simp [h,f,Register.value]
    · simp [Circuits.eval,f,he.name hn,he.name hi,he.name hj,he.name hl]
  | not _ ih =>
    obtain ⟨D,p,d,⟨u,hu⟩,he⟩ := ih k (t+1) hr
    refine ⟨fun a n => .neg (D a n),p,d+1,?_,fun a b h hs => ?_⟩
    · refine ⟨.choose (.test (.atEnd t)) (.test (.ask .neg (.constant 1)))
        (.and (.test (.eq (.port t) (.constant 0))) u),fun a q h => ?_⟩
      by_cases ht : q.path.length ≤ t <;>
        simp [Code.accepts,Program.accepts,hu a q h,ht,describes,Register.value]
    · obtain ⟨hc,hv⟩ := he a b h hs
      exact ⟨.neg hc,by simp [Circuits.eval,← hv]⟩
  | and _ _ ih ik =>
    obtain ⟨D,p,d,⟨u,hu⟩,he⟩ := ih k (t+1) hr
    obtain ⟨E,q,e,⟨v,hv⟩,hf⟩ := ik k (t+1) hr
    refine ⟨fun a n => .fan .all 2 (fun i => if i.val = 0 then D a n else E a n),
      p+q+C 2,d+e+1,?_,fun a b h hs => ?_⟩
    · refine ⟨.choose (.test (.atEnd t)) (.test (.ask .all (.constant 2)))
        (.and (.test (.lt (.port t) (.constant 2)))
          (.choose (.test (.eq (.port t) (.constant 0))) u v)),fun a r h => ?_⟩
      have hh (j : ℕ) : (Register.constant j).value r = j := rfl
      simp only [Code.accepts_choose,Code.accepts,Program.accepts_ask,Program.accepts_eq,
        Program.accepts,hh,hu a r h,hv a r h,describes,kindOf]
      by_cases ht : r.path.length ≤ t
      · simp [ht]
      by_cases hl : (Register.port t).value r < 2
      · by_cases hz : (Register.port t).value r = 0 <;> simp [ht,hl,hz]
      · simp [ht,hl]
    · obtain ⟨hc,hv⟩ := he a b h hs
      obtain ⟨hd,hw⟩ := hf a b h hs
      refine ⟨.fan (by simp) ?_,by simp [Circuits.eval,Op.eval,Fin.forall_fin_two,hv,hw]⟩
      intro i
      split
      · exact hc.mono (by simp only [eval_add,eval_C]; omega) (by omega)
      · exact hd.mono (by simp only [eval_add,eval_C]; omega) (by omega)
  | @witness A Γ f p h hw _ ih =>
    obtain ⟨i,hi⟩ := h.cap k
    obtain ⟨D,q,d,hu,he⟩ := ih (k+i) (t+1) (indexed_up hr t)
    refine ⟨orGate i D,poly i+q,d+1,fan (f := fun _ n => (2^(n.size+1))^i) .any
      (.capacity i) (fun _ _ _ => rfl) hu,fun a b hb hs => ?_⟩
    rw [eval_add]
    constructor
    · exact .fan ((cap_le _ i).trans (Nat.le_add_right _ _))
        (fun j => (he _ _ (hb.up j.val) (hs.extend (i := i) j.isLt)).1.mono (Nat.le_add_left _ _) le_rfl)
    simp only [orGate,Circuits.eval,Op.eval,decide_eq_true_eq]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j.val,(he _ _ (hb.up j.val) (hs.extend (i := i) j.isLt)).2.mp hj⟩
    · intro hp
      obtain ⟨j,hj,hj'⟩ := hw b hp
      have ht := hj.trans_lt (hi b hs)
      exact ⟨⟨j,ht⟩,(he _ _ (hb.up j) (hs.extend ht)).2.mpr hj'⟩
  | @oracle A Γ w h _ ih =>
    obtain ⟨i,hi⟩ := h.term.cap k
    obtain ⟨D,q,d,hu,he⟩ := ih (k+i) (t+1) (indexed_up hr t)
    obtain ⟨u,hr'⟩ := register hr h
    refine ⟨query (fun a => (w a).length) D,poly i+q,d+1,
      fan (f := fun a _ => (w a).length) (.extra ()) u hr' hu,fun a b hb hs => ?_⟩
    rw [eval_add,query,hb.name h]
    constructor
    · exact .fan ((hi b hs).le.trans ((cap_le _ i).trans (Nat.le_add_right _ _)))
        (fun j => (he _ _ (hb.up j.val) (hs.extend (j.isLt.trans (hi b hs)))).1.mono
          (Nat.le_add_left _ _) le_rfl)
    simp only [Circuits.eval,Op.eval,decide_eq_true_eq]
    apply Iff.of_eq
    apply congrArg O
    apply List.ext_getElem
    · simp
    intro j _ hj
    rw [List.getElem_ofFn]
    exact Bool.eq_iff_iff.mpr (by simpa [bitAt,hj] using
      (he _ _ (hb.up j) (hs.extend (hj.trans (hi b hs)))).2)

theorem Test.compiled {L : Language} (h : Test F O root L) :
    ∃ (f : ∀ n, Circuit Unit n) (p : ℕ[X]) (d : ℕ) (u : Code),
      (∀ n, Fits (p.eval n) d (f n)) ∧
      (∀ w : Word, Circuits.eval (fun _ => O) w (f w.length) = true ↔ L w) ∧
      (∀ q, u.accepts F q ↔ describes q 0 (f q.n)) := by
  let R := fun w : Word => fun q : Request => w = List.replicate q.n false
  have hr : Indexed root R := by
    rintro _ (rfl : _ = List.length)
    exact ⟨.length,fun w q he => by rw [he]; exact List.length_replicate.symm⟩
  obtain ⟨D,p,d,⟨u,hu⟩,he⟩ := compile h 1 0 hr
  have hv (w : Word) : same root (List.replicate w.length false) w := by
    rintro _ (rfl : _ = List.length)
    exact List.length_replicate
  have hs (w : Word) : Scoped root 1 w := by
    rintro _ (rfl : _ = List.length)
    change w.length < capacity w 1
    rw [capacity,pow_one]
    exact Nat.size_le.mp (by omega)
  refine ⟨circuitAt D,p,d,u,fun n => ?_,fun w => (he _ _ (hv w) (hs w)).2,
    fun q => hu _ q rfl⟩
  have good (w : Word) : Fits (p.eval w.length) d (circuitAt D w.length) :=
    (he _ _ (hv w) (hs w)).1
  exact Eq.mp (congrArg (fun j => Fits (p.eval j) d (circuitAt D j))
    List.length_replicate) (good (List.replicate n false))

end PlanarHgas.Circuits.FO.Relative
