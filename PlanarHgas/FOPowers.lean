import PlanarHgas.FOCounting

/-! A nonnegative integer presented as a polynomial number of powers
of two, each included according to a uniform predicate. Repetitions
are allowed. Multiplication uses the Cartesian product of the lists. -/

namespace PlanarHgas.Circuits.FO

open BitWords FixedField Finset
open scoped Classical

structure Powers where
  count : Word → ℕ
  limit : Word → ℕ
  exponent : Word × ℕ → ℕ
  active : Word × ℕ → Prop
  num : Value majority root count
  top : Value majority root limit
  exp : Value majority root.up exponent
  test : Bare majority root.up active
  bound : ∀ w i, i < count w → exponent (w,i) ≤ limit w

namespace Powers

noncomputable def term (p : Powers) (w : Word) (i : ℕ) : ℕ :=
  if p.active (w,i) then 2^p.exponent (w,i) else 0

noncomputable def total (p : Powers) (w : Word) := ∑ i ∈ range (p.count w), p.term w i

def single (P : Word → Prop) (h : Bare majority root P) : Powers where
  count _ := 1
  limit _ := 0
  exponent _ := 0
  active a := P a.1
  num := .const 1
  top := .const 0
  exp := .const 0
  test := h.fst
  bound _ _ _ := le_rfl

theorem total_single (P : Word → Prop) (h : Bare majority root P) (w : Word) :
    (single P h).total w = if P w then 1 else 0 := by simp [single,total,term]

def append (p q : Powers) : Powers where
  count w := p.count w + q.count w
  limit w := p.limit w + q.limit w
  exponent a := if a.2 < p.count a.1 then p.exponent a else q.exponent (a.1,a.2-p.count a.1)
  active a := if a.2 < p.count a.1 then p.active a else q.active (a.1,a.2-p.count a.1)
  num := p.num.add q.num
  top := p.top.add q.top
  exp := Value.ite (Value.snd.lt p.num.fst) p.exp (q.exp.slide.atArg (Value.snd.sub p.num.fst))
  test := (Value.snd.lt p.num.fst).ite p.test (q.test.slide.atArg (Value.snd.sub p.num.fst))
  bound w i hi := by
    dsimp
    split
    · rename_i h
      exact (p.bound w i h).trans (Nat.le_add_right _ _)
    · exact (q.bound w _ (by omega : i-p.count w < q.count w)).trans (Nat.le_add_left _ _)

theorem total_append (p q : Powers) (w : Word) :
    (append p q).total w = p.total w + q.total w := by
  change (∑ i ∈ range (p.count w + q.count w), _) = _
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl (fun i hi => by simp [term,append,mem_range.mp hi])
  · exact sum_congr rfl (fun i _ => by simp [term,append])

def times (p q : Powers) : Powers where
  count w := p.count w * q.count w
  limit w := p.limit w + q.limit w
  exponent a := p.exponent (a.1,a.2/q.count a.1) + q.exponent (a.1,a.2%q.count a.1)
  active a := p.active (a.1,a.2/q.count a.1) ∧ q.active (a.1,a.2%q.count a.1)
  num := p.num.mul q.num
  top := p.top.add q.top
  exp := (p.exp.slide.atArg (Value.snd.div q.num.fst)).add
    (q.exp.slide.atArg (Value.snd.mod q.num.fst))
  test := (p.test.slide.atArg (Value.snd.div q.num.fst)).and
    (q.test.slide.atArg (Value.snd.mod q.num.fst))
  bound w i hi := by
    have hq : 0 < q.count w := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hi
    exact Nat.add_le_add (p.bound _ _ ((Nat.div_lt_iff_lt_mul hq).mpr hi))
      (q.bound _ _ (Nat.mod_lt _ hq))

theorem total_times (p q : Powers) (w : Word) :
    (times p q).total w = p.total w * q.total w := by
  have ht (i : ℕ) : (times p q).term w i = p.term w (i / q.count w) * q.term w (i % q.count w) := by
    by_cases hp : p.active (w,i/q.count w) <;> by_cases hq : q.active (w,i%q.count w) <;>
      simp [term,times,hp,hq,pow_add]
  change (∑ i ∈ range (p.count w * q.count w), (times p q).term w i) = _
  simp_rw [ht]
  rw [sum_flat (p.count w) (q.count w) (fun i j => p.term w i * q.term w j)]
  simp [total,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

end Powers

def Presented (f : Word → ℝ) : Prop :=
  ∃ p q : Powers, ∀ w, f w = (p.total w : ℝ) - q.total w

namespace Presented

variable {f g : Word → ℝ}

theorem indicator (P : Word → Prop) (h : Bare majority root P) :
    Presented (fun w => if P w then 1 else 0) := by
  refine ⟨Powers.single P h,Powers.single (fun _ => False) (Bare.const _ _ False),fun w => ?_⟩
  simp [Powers.total_single]

theorem zero : Presented 0 := by simpa [Pi.zero_def] using indicator (fun _ => False) (.const _ _ _)

theorem one : Presented 1 := by simpa [Pi.one_def] using indicator (fun _ => True) (.const _ _ _)

theorem neg (hf : Presented f) : Presented (-f) := by
  obtain ⟨p,q,h⟩ := hf
  exact ⟨q,p,fun w => by rw [Pi.neg_apply,h,neg_sub]⟩

theorem add (hf : Presented f) (hg : Presented g) : Presented (f+g) := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,s,k⟩ := hg
  refine ⟨p.append r,q.append s,fun w => ?_⟩
  rw [Pi.add_apply,h,k,Powers.total_append,Powers.total_append]
  push_cast
  ring

theorem mul (hf : Presented f) (hg : Presented g) : Presented (f*g) := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,s,k⟩ := hg
  refine ⟨(p.times r).append (q.times s),(p.times s).append (q.times r),fun w => ?_⟩
  simp only [Pi.mul_apply,h,k,Powers.total_append,Powers.total_times]
  push_cast
  ring

end Presented

def presentedRing : Subring (Word → ℝ) where
  carrier := {f | Presented f}
  add_mem' := Presented.add
  zero_mem' := Presented.zero
  neg_mem' := Presented.neg
  one_mem' := Presented.one
  mul_mem' := Presented.mul

end PlanarHgas.Circuits.FO
