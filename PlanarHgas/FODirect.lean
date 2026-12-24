import PlanarHgas.FOSerial

/-! Direct connection on tree addresses. The root has the empty
address. Appending port j names the j-th input to a gate. The
descriptor records a literal bit, an input index, or the exact fan-in.
A path going through a nonexistent port matches no descriptor. -/

namespace PlanarHgas.Circuits.FO.Serial

open BitWords FixedField

def kindOf : Op Unit → Kind
  | .all => .all
  | .any => .any
  | .extra _ => .oracle

def describes {n : ℕ} (q : Request) (t : ℕ) : Circuit Unit n → Prop
  | .const b => q.path.length ≤ t ∧ q.kind = .fixed ∧ q.arg = b.toNat
  | .input i => q.path.length ≤ t ∧ q.kind = .input ∧ q.arg = i.val
  | .neg c => if q.path.length ≤ t then q.kind = .neg ∧ q.arg = 1
      else (Register.port t).value q = 0 ∧ describes q (t+1) c
  | .fan op r cs => if q.path.length ≤ t then q.kind = kindOf op ∧ q.arg = r
      else if h : (Register.port t).value q < r then
        describes q (t+1) (cs ⟨_,h⟩) else False

variable {A : Type} {Γ : Context A} {D : Family A} {R : A → Request → Prop}

def Indexed (Γ : Context A) (R : A → Request → Prop) : Prop :=
  ∀ f ∈ Γ.vars, ∃ x : Register, ∀ a q, R a q → x.value q = f a

private theorem Indexed.name (h : Indexed Γ R) {f} (hf : Name Γ f) :
    ∃ x : Register, ∀ a q, R a q → x.value q = f a := by
  cases hf with
  | var hf => exact h _ hf
  | const c => exact ⟨.constant c,fun _ _ _ => rfl⟩

private def next (R : A → Request → Prop) (t : ℕ) (a : A × ℕ) (q : Request) :=
  R a.1 q ∧ a.2 = (Register.port t).value q

private theorem Indexed.up (h : Indexed Γ R) (t : ℕ) : Indexed Γ.up (next R t) := by
  rintro _ (⟨f,rfl⟩|he)
  · obtain ⟨x,hx⟩ := h _ f.property
    exact ⟨x,fun a q hr => hx a.1 q hr.1⟩
  · rw [Set.mem_singleton_iff.mp he]
    exact ⟨.port t,fun a q hr => hr.2.symm⟩

def Checks (D : Family A) (R : A → Request → Prop) (t : ℕ) :=
  ∃ p : Program, ∀ a q, R a q → (p.accepts q ↔ describes q t (D a q.n))

private theorem leaf {f : A → Bool} (t : ℕ) (p : Program)
    (hp : ∀ a q, R a q → (p.accepts q ↔ f a = true)) :
    Checks (fun a _ => .const (f a)) R t := by
  refine ⟨.and (.atEnd t) (.choose p (.ask .fixed (.constant 1)) (.ask .fixed (.constant 0))),
    fun a q h => ?_⟩
  simp only [Program.accepts,Program.accepts_choose,Program.accepts_ask,hp a q h,describes]
  cases f a <;> simp [Register.value]

private theorem fan {t : ℕ} {f : A → ℕ → ℕ} {D : Family (A × ℕ)} (op : Op Unit)
    (r : Register) (hr : ∀ a q, R a q → r.value q = f a q.n)
    (h : Checks D (next R t) (t+1)) :
    Checks (fun a n => .fan op (f a n) (fun i => D (a,i.val) n)) R t := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.choose (.atEnd t) (.ask (kindOf op) r) (.and (.lt (.port t) r) p),fun a q h => ?_⟩
  have ht := hp (a,(Register.port t).value q) q ⟨h,rfl⟩
  simp only [Program.accepts_choose,Program.accepts_ask,Program.accepts,ht,hr a q h,describes]
  by_cases he : q.path.length ≤ t
  · simp [he]
  by_cases hl : (Register.port t).value q < f a q.n <;> simp [he,hl]

theorem compile (h : Schema Γ D) (t : ℕ) (hr : Indexed Γ R) : Checks D R t := by
  induction h generalizing t with
  | eq h g =>
    obtain ⟨x,hx⟩ := hr.name h
    obtain ⟨y,hy⟩ := hr.name g
    exact leaf t (.eq x y) (fun a q h => by simp [hx a q h,hy a q h])
  | lt h g =>
    obtain ⟨x,hx⟩ := hr.name h
    obtain ⟨y,hy⟩ := hr.name g
    exact leaf t (.lt x y) (fun a q h => by simp [Program.accepts,hx a q h,hy a q h])
  | bit h g =>
    obtain ⟨x,hx⟩ := hr.name h
    obtain ⟨y,hy⟩ := hr.name g
    exact leaf t (.bit x y) (fun a q h => by simp [Program.accepts,hx a q h,hy a q h])
  | @read A Γ f h =>
    obtain ⟨x,hx⟩ := hr.name h
    refine ⟨.and (.atEnd t) (.choose (.lt x .length) (.ask .input x) (.ask .fixed (.constant 0))),
      fun a q ha => ?_⟩
    by_cases hf : f a < q.n <;> simp [Program.accepts,readGate,hx a q ha,
      show Register.length.value q = q.n from rfl,hf,describes,show (Register.constant 0).value q = 0 from rfl]
  | neg _ ih =>
    obtain ⟨p,hp⟩ := ih (t+1) hr
    refine ⟨.choose (.atEnd t) (.ask .neg (.constant 1))
      (.and (.eq (.port t) (.constant 0)) p),fun a q h => ?_⟩
    by_cases he : q.path.length ≤ t <;>
      simp [Program.accepts,hp a q h,he,describes,Register.value]
  | and _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih (t+1) hr
    obtain ⟨r,hr'⟩ := ik (t+1) hr
    refine ⟨.choose (.atEnd t) (.ask .all (.constant 2)) (.and (.lt (.port t) (.constant 2))
      (.choose (.eq (.port t) (.constant 0)) p r)),fun a q h => ?_⟩
    have hh (j : ℕ) : (Register.constant j).value q = j := rfl
    simp only [Program.accepts_choose,Program.accepts_ask,Program.accepts_eq,
      Program.accepts,hh,hp a q h,hr' a q h,describes,kindOf]
    by_cases he : q.path.length ≤ t
    · simp [he]
    by_cases hl : (Register.port t).value q < 2
    · by_cases hz : (Register.port t).value q = 0 <;> simp [he,hl,hz]
    · simp [he,hl]
  | @any A Γ k D _ ih =>
    exact fan (f := fun _ n => (2^(n.size+1))^k) .any (.capacity k)
      (fun _ _ _ => rfl) (ih (t+1) (hr.up t))
  | @oracle A Γ f D h _ ih =>
    obtain ⟨x,hx⟩ := hr.name h
    exact fan (f := fun a _ => f a) (.extra ()) x hx (ih (t+1) (hr.up t))

theorem direct {D : Family Word} (h : Schema root D) :
    ∃ p : Program, ∀ q : Request,
      p.run (encode q) = true ↔ describes q 0 (circuitAt D q.n) := by
  let R := fun w : Word => fun q : Request => w = List.replicate q.n false
  have hr : Indexed root R := by
    rintro _ (rfl : _ = List.length)
    exact ⟨.length,fun w q he => by rw [he]; exact List.length_replicate.symm⟩
  obtain ⟨p,hp⟩ := compile h 0 hr
  exact ⟨p,fun q => (p.correct _).trans (hp _ q rfl)⟩

end PlanarHgas.Circuits.FO.Serial
