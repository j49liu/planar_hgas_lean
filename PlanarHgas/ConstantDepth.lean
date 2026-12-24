import PlanarHgas.MajorityWires

/-! Constant-depth Boolean circuits and substitution.

A circuit is written as a tree with one node per occurrence, so copying a
subcircuit is charged for every copy. The fan-in bound and the depth
bound imply a polynomial bound on all nodes, including input leaves.
There are no extra gates in AC⁰. For TC⁰ the one additional gate type
is majority, and for a reduction it is the target language oracle. -/

namespace PlanarHgas.Circuits

open BitWords Polynomial FixedField

abbrev Language := Word → Prop

inductive Op (G : Type)
  | all
  | any
  | extra (g : G)

inductive Circuit (G : Type) (n : ℕ)
  | const (b : Bool)
  | input (i : Fin n)
  | neg (c : Circuit G n)
  | fan (op : Op G) (r : ℕ) (children : Fin r → Circuit G n)

variable {G H : Type} {n m r d e M N : ℕ}

noncomputable def Op.eval (g : G → Language) (a : Fin r → Bool) : Op G → Bool
  | .all => decide (∀ i, a i = true)
  | .any => decide (∃ i, a i = true)
  | .extra b => by classical exact decide (g b (List.ofFn a))

noncomputable def eval (g : G → Language) (w : Word) : Circuit G n → Bool
  | .const b => b
  | .input i => bitAt w i.val
  | .neg c => !(eval g w c)
  | .fan op _ cs => op.eval g (fun i => eval g w (cs i))

def nodes : Circuit G n → ℕ
  | .const _ | .input _ => 1
  | .neg c => nodes c + 1
  | .fan _ _ cs => (∑ i, nodes (cs i)) + 1

/-- The first parameter bounds the fan-in of every unbounded gate.
The second is a depth bound. -/
inductive Fits (M : ℕ) : ℕ → Circuit G n → Prop
  | const {d b} : Fits M d (.const b)
  | input {d i} : Fits M d (.input i)
  | neg {d c} : Fits M d c → Fits M (d+1) (.neg c)
  | fan {d op r cs} : r ≤ M → (∀ i, Fits M d (cs i)) → Fits M (d+1) (.fan op r cs)

theorem Fits.mono {c : Circuit G n} (h : Fits M d c) (hm : M ≤ N) (hd : d ≤ e) : Fits N e c := by
  induction h generalizing e with
  | const => exact .const
  | input => exact .input
  | neg _ ih =>
    cases e with
    | zero => omega
    | succ e => exact .neg (ih (by omega))
  | fan hr _ ih =>
    cases e with
    | zero => omega
    | succ e => exact .fan (hr.trans hm) (fun i => ih i (by omega))

theorem Fits.nodes_le {c : Circuit G n} (h : Fits M d c) : nodes c ≤ (M+2)^d := by
  induction h with
  | const | input => exact Nat.one_le_pow _ _ (by omega)
  | @neg d c _ ih =>
    rw [nodes,pow_succ, Nat.mul_add, Nat.mul_two]
    have := Nat.pow_pos (n := d) (show 0 < M+2 by omega)
    omega
  | @fan d op r cs hr _ ih =>
    have hsum := Finset.sum_le_card_nsmul Finset.univ (fun i => nodes (cs i))
      ((M+2)^d) (fun i _ => ih i)
    rw [Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hsum
    have := hsum.trans (Nat.mul_le_mul_right _ hr)
    have := Nat.pow_pos (n := d) (show 0 < M+2 by omega)
    rw [nodes,pow_succ',Nat.add_mul,two_mul]
    omega

/-- Substitute one circuit for each input, keeping the order of the ports. -/
def plug (a : Fin m → Circuit G n) : Circuit G m → Circuit G n
  | .const b => .const b
  | .input i => a i
  | .neg c => .neg (plug a c)
  | .fan op r cs => .fan op r (fun i => plug a (cs i))

theorem eval_plug (g : G → Language) (w : Word) (a : Fin m → Circuit G n) (c : Circuit G m) :
    eval g w (plug a c) = eval g (List.ofFn (fun i => eval g w (a i))) c := by
  induction c with
  | const => rfl
  | input i => simp [eval,plug,bitAt,i.isLt]
  | neg c ih => simp only [eval,plug,ih]
  | fan op r cs ih => simp only [eval,plug,ih]

theorem Fits.plug {c : Circuit G m} {a : Fin m → Circuit G n}
    (hc : Fits M d c) (ha : ∀ i, Fits M e (a i)) : Fits M (e+d) (Circuits.plug a c) := by
  induction hc with
  | const => exact .const
  | @input _ i => exact (ha i).mono le_rfl (Nat.le_add_right _ _)
  | neg _ ih => exact .neg ih
  | fan hr _ ih => exact .fan hr ih

theorem poly_mono (p : ℕ[X]) (h : m ≤ n) : p.eval m ≤ p.eval n := by
  rw [eval_eq_sum_range,eval_eq_sum_range]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i))

/-- A nonuniform family. Both the depth and the polynomial are fixed
before quantification over the input lengths. -/
def Computes (g : G → Language) (L : Language) : Prop :=
  ∃ (p : ℕ[X]) (d : ℕ) (f : ∀ n, Circuit G n),
    (∀ n, Fits (p.eval n) d (f n)) ∧ (∀ w : Word, eval g w (f w.length) = true ↔ L w)

theorem Computes.size {g : G → Language} {L : Language} (h : Computes g L) :
    ∃ (p q : ℕ[X]) (d : ℕ) (f : ∀ n, Circuit G n),
      (∀ n, Fits (p.eval n) d (f n) ∧ nodes (f n) ≤ q.eval n) ∧
      (∀ w : Word, eval g w (f w.length) = true ↔ L w) := by
  obtain ⟨p,d,f,hf,he⟩ := h
  exact ⟨p,(p+C 2)^d,d,f,fun n => ⟨hf n,by simpa using (hf n).nodes_le⟩,he⟩

def AC0 (L : Language) := Computes (fun x : Empty => nomatch x) L
def TC0 (L : Language) := Computes (fun _ : Unit => majority) L
def OracleAC0 (A L : Language) := Computes (fun _ : Unit => A) L
def TC0Hard (A : Language) := ∀ L, TC0 L → OracleAC0 A L

theorem input_word (w : Word) : List.ofFn (fun i : Fin w.length => bitAt w i.val) = w := by
  convert List.ofFn_get w using 1
  congr 1
  funext i
  simp [bitAt]

theorem oracle_self (A : Language) : OracleAC0 A A := by
  refine ⟨X,1,fun n => .fan (.extra ()) n Circuit.input,
    fun n => .fan (by simp) (fun _ => .input),fun w => ?_⟩
  simp only [eval,Op.eval,input_word,decide_eq_true_eq]

end PlanarHgas.Circuits
