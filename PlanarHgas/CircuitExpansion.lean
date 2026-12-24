import PlanarHgas.CircuitBlock

/-! Expanding a fixed integer polynomial in binary inputs produces
polynomially many signed powers of two. Multiplication forms all pairs
of atoms and takes the conjunction of the corresponding bits. -/

namespace PlanarHgas.Circuits.Arithmetic

open BitWords Polynomial

variable {n M N d e : ℕ} {xs ys : List (Atom n)} {f g : Word → ℝ}

noncomputable def Atom.value (a : Atom n) (w : Word) : ℤ := a.sign w * 2^a.exponent

@[simp] theorem total_nil (w : Word) : total ([] : List (Atom n)) w = 0 := rfl

@[simp] theorem total_cons (a : Atom n) (xs : List (Atom n)) (w : Word) :
    total (a::xs) w = a.value w + total xs w := by simp [total,weighted,Atom.value]

theorem total_append (xs ys : List (Atom n)) (w : Word) :
    total (xs ++ ys) w = total xs w + total ys w := by simp [total,weighted]

def Atom.flip (a : Atom n) := {a with negative := !a.negative}

def Atom.mul (a b : Atom n) : Atom n :=
  ⟨.fan .all 2 (pair a.gate b.gate), a.negative ^^ b.negative, a.exponent+b.exponent⟩

theorem total_flip (xs : List (Atom n)) (w : Word) :
    total (xs.map Atom.flip) w = -total xs w := by
  have hf (a : Atom n) : a.flip.value w = -a.value w := by
    obtain ⟨c,b,k⟩ := a
    cases b <;> simp [Atom.value,Atom.sign,Atom.flip] <;> split <;> simp
  induction xs with
  | nil => simp
  | cons a xs ih => simp [hf,ih,add_comm]

theorem Atom.mul_value (a b : Atom n) (w : Word) :
    (a.mul b).value w = a.value w * b.value w := by
  have hs : (a.mul b).sign w = a.sign w * b.sign w := by
    have he : val w (a.mul b).gate = true ↔ val w a.gate = true ∧ val w b.gate = true := by
      simp [val,Atom.mul,eval,Op.eval,Fin.forall_fin_two,pair]
    unfold sign
    rw [if_congr he rfl rfl]
    cases ha : val w a.gate <;> cases hb : val w b.gate <;> simp [mul]
    cases a.negative <;> cases b.negative <;> decide
  rw [value,hs,value,value]
  simp only [mul,pow_add]
  ring

def times (xs ys : List (Atom n)) := xs.flatMap (fun a => ys.map (Atom.mul a))

theorem total_times (xs ys : List (Atom n)) (w : Word) :
    total (times xs ys) w = total xs w * total ys w := by
  have h (a : Atom n) : total (ys.map (Atom.mul a)) w = a.value w * total ys w := by
    induction ys with
    | nil => simp
    | cons b ys ih => simp [Atom.mul_value,ih,mul_add]
  induction xs with
  | nil => simp [times]
  | cons a xs ih =>
    rw [show times (a::xs) ys = ys.map (Atom.mul a) ++ times xs ys from rfl,
      total_append,h,ih,total_cons,add_mul]

structure Budget (M d : ℕ) (xs : List (Atom n)) : Prop where
  length : xs.length ≤ M
  exponents : ∀ a ∈ xs, a.exponent ≤ M
  gates : ∀ a ∈ xs, Fits M d a.gate

theorem Budget.flip (hx : Budget M d xs) : Budget M d (xs.map Atom.flip) := by
  refine ⟨by simpa using hx.length,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hx.exponents b hb
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hx.gates b hb

theorem Budget.append (hx : Budget M d xs) (hy : Budget N e ys) :
    Budget (M+N) (d+e) (xs++ys) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add hx.length hy.length,?_,?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim
      (fun h => (hx.exponents _ h).trans (Nat.le_add_right _ _))
      (fun h => (hy.exponents _ h).trans (Nat.le_add_left _ _))
  · intro a ha
    exact (List.mem_append.mp ha).elim
      (fun h => (hx.gates _ h).mono (by omega) (by omega))
      (fun h => (hy.gates _ h).mono (by omega) (by omega))

theorem Budget.times (hx : Budget M d xs) (hy : Budget N e ys) :
    Budget (M*N+M+N+2) (d+e+1) (Arithmetic.times xs ys) := by
  refine ⟨?_,?_,?_⟩
  · have hl : (Arithmetic.times xs ys).length = xs.length * ys.length := by
      simp [Arithmetic.times,List.length_flatMap]
    rw [hl]
    have := Nat.mul_le_mul hx.length hy.length
    omega
  · intro a ha
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact (Nat.add_le_add (hx.exponents _ hu) (hy.exponents _ hv)).trans (by omega)
  · intro a ha
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact .fan (by omega) (pair_fits ((hx.gates _ hu).mono (by omega) (by omega))
      ((hy.gates _ hv).mono (by omega) (by omega)))

def Expanded (f : Word → ℝ) :=
  ∃ (p : ℕ[X]) (d : ℕ), ∀ n, ∃ xs : List (Atom n), Budget (p.eval n) d xs ∧
    ∀ w : Word, w.length = n → (total xs w : ℝ) = f w

theorem Expanded.zero : Expanded 0 := by
  refine ⟨0,0,fun n => ⟨[],⟨by simp,by simp,by simp⟩,?_⟩⟩
  simp

theorem Expanded.one : Expanded 1 := by
  refine ⟨1,0,fun n => ⟨[⟨.const true,false,0⟩],⟨by simp,by simp,?_⟩,?_⟩⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact .const
  · simp [Atom.value,Atom.sign,val,eval]

theorem Expanded.neg (hf : Expanded f) : Expanded (-f) := by
  obtain ⟨p,d,h⟩ := hf
  refine ⟨p,d,fun n => ?_⟩
  obtain ⟨xs,hx,he⟩ := h n
  exact ⟨_,hx.flip,fun w hw => by rw [total_flip,Int.cast_neg,he w hw]; rfl⟩

theorem Expanded.add (hf : Expanded f) (hg : Expanded g) : Expanded (f+g) := by
  obtain ⟨p,d,h⟩ := hf
  obtain ⟨q,e,h'⟩ := hg
  refine ⟨p+q,d+e,fun n => ?_⟩
  obtain ⟨xs,hx,he⟩ := h n
  obtain ⟨ys,hy,he'⟩ := h' n
  rw [eval_add]
  exact ⟨_,hx.append hy,fun w hw => by rw [total_append,Int.cast_add,he w hw,he' w hw]; rfl⟩

theorem Expanded.mul (hf : Expanded f) (hg : Expanded g) : Expanded (f*g) := by
  obtain ⟨p,d,h⟩ := hf
  obtain ⟨q,e,h'⟩ := hg
  refine ⟨p*q+p+q+C 2,d+e+1,fun n => ?_⟩
  obtain ⟨xs,hx,he⟩ := h n
  obtain ⟨ys,hy,he'⟩ := h' n
  simp only [eval_add,eval_mul,eval_C]
  exact ⟨_,hx.times hy,fun w hw => by rw [total_times,Int.cast_mul,he w hw,he' w hw]; rfl⟩

def expandedRing : Subring (Word → ℝ) where
  carrier := {f | Expanded f}
  zero_mem' := Expanded.zero
  one_mem' := Expanded.one
  add_mem' := Expanded.add
  mul_mem' := Expanded.mul
  neg_mem' := Expanded.neg

theorem Expanded.positive (hf : Expanded f) : TC0 (fun w => 0 < f w) := by
  obtain ⟨p,d,h⟩ := hf
  choose xs hx he using h
  have ht (n : ℕ) := sign_test (hx n).length (hx n).exponents (hx n).gates
  unfold Test at ht
  choose c hc hc' using ht
  refine ⟨p+1 + (C 4*(p*(C 8*(p+1)))+C 4),d+11,c,fun n => ?_,fun w => ?_⟩
  · simpa [signCost] using hc n
  · simp only [← he w.length w rfl,Int.cast_pos]
    exact hc' w.length w

end PlanarHgas.Circuits.Arithmetic
