import PlanarHgas.FPList

/-! Unary clocks constructed from the bits of the input. The loop
bounds here are proved in the original model with no extra primitives. -/
namespace PlanarHgas.BitModel
open BitWords Polynomial List

variable {A B : Type} [Width A] [Width B]

class HasFuel (A : Type) [Width A] : Prop where
  ticks : FP (fun x : A => List.replicate (bits x) ())

instance : HasFuel Bool := ⟨.const [()]⟩
instance : HasFuel Unit := ⟨.const [()]⟩

instance : HasFuel ℕ := by
  constructor
  apply ((FP.const ()).map.comp FP.natWord).congr
  intro n
  simpa only [length_natWord,bits_nat] using (List.map_const (l := natWord n) (b := ()))

instance : HasFuel ℤ := by
  constructor
  apply ((FP.const ()).map.comp FP.intWord).congr
  intro n
  simpa only [length_intWord,bits_int] using (List.map_const (l := intWord n) (b := ()))

instance [HasFuel A] [HasFuel B] : HasFuel (A × B) := by
  constructor
  apply ((HasFuel.ticks.comp FP.id.fst).append (HasFuel.ticks.comp FP.id.snd)).congr
  rintro ⟨a,b⟩
  rw [bits_pair,replicate_add]

instance : HasFuel ℚ := by
  constructor
  exact (HasFuel.ticks.comp (FP.id.num.pair FP.id.den.toInt)).congr (by intro x; rfl)

instance [HasFuel A] : HasFuel (Option A) := by
  constructor
  apply (FP.id.option (FP.const [()]) ((FP.const ()).cons (HasFuel.ticks.comp FP.id.snd))).congr
  rintro (_|x)
  · rfl
  · rw [bits_some,replicate_succ]; rfl


instance [HasFuel A] : HasFuel (List A) := by
  constructor
  apply ((FP.const ()).cons HasFuel.ticks).flatMap.congr
  intro xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [flatMap_cons,ih,bits_cons,replicate_succ,replicate_add]
    rfl

private theorem mul_ticks (m n : ℕ) :
    (List.replicate m ()).flatMap (fun _ => List.replicate n ()) =
    List.replicate (m*n) () := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [replicate_succ,flatMap_cons,ih,Nat.succ_mul,Nat.add_comm,replicate_add]

theorem poly_ticks [HasFuel A] (p : ℕ[X]) :
    FP (fun a : A => List.replicate (p.eval (bits a)) ()) := by
  induction p using Polynomial.induction_on with
  | C a => simp only [eval_C]; exact .const _
  | add p q hp hq => exact (hp.append hq).congr (by intro x; rw [eval_add,replicate_add])
  | monomial i a ih =>
    apply ((HasFuel.ticks.comp FP.id.fst).flatMap.comp ih.attachInput).congr
    intro x
    rw [List.flatMap_map,pow_succ,← mul_assoc]
    simp only [eval_mul,eval_X]
    exact mul_ticks _ _


variable [HasFuel A] {n : A → ℕ}

theorem FP.unary (hn : FP n) (p : ℕ[X]) (hp : ∀ a, n a ≤ p.eval (bits a)) :
    FP (fun a => List.replicate (n a) ()) :=
  ((poly_ticks p).take hn).congr (fun x => by rw [take_replicate,min_eq_left (hp x)])

theorem FP.replicate {v : A → B} (hn : FP n) (hv : FP v) (p : ℕ[X])
    (hp : ∀ a, n a ≤ p.eval (bits a)) :
    FP (fun a => List.replicate (n a) (v a)) := by
  apply ((hn.unary p hp).mapWith (hv.comp FP.id.fst)).congr
  intro a
  exact (List.map_const (l := List.replicate (n a) ()) (b := v a)).trans
    (by rw [length_replicate])

theorem FP.width {f : B → A} (hf : FP f) :
    FP (fun x => Width.bits (f x)) :=
  (HasFuel.ticks.comp hf).length.congr (by simp)

end PlanarHgas.BitModel
