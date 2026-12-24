import PlanarHgas.ConstantDepth

/-! A layered circuit with explicit source addresses and arbitrary
fan-out. The depth is the number of layers. At each layer the available
sources are primary inputs and gates of the preceding layer. Identity
wires can be represented by unary AND gates. The equivalence below
justifies using unshared circuits for substitution at constant depth. -/

namespace PlanarHgas.Circuits

open BitWords FixedField Polynomial

variable {G : Type} {n m r d M N : ℕ}

inductive Gate (G : Type) (n m : ℕ)
  | const (b : Bool)
  | input (i : Fin n)
  | neg (j : Fin m)
  | fan (op : Op G) (k : ℕ) (source : Fin k → Fin m)

def Gate.ports : Gate G n m → ℕ
  | .const _ => 0
  | .input _ | .neg _ => 1
  | .fan _ k _ => k

noncomputable def Gate.value (g : G → Language) (w : Word) (x : Fin m → Bool) :
    Gate G n m → Bool
  | .const b => b
  | .input i => bitAt w i.val
  | .neg j => !(x j)
  | .fan op _ f => op.eval g (fun i => x (f i))

inductive Network (G : Type) (n : ℕ) : ℕ → ℕ → Type
  | start : Network G n 0 0
  | layer {d m r : ℕ} (prior : Network G n d m) (gates : Fin r → Gate G n m) :
      Network G n (d+1) r

namespace Network

noncomputable def value (g : G → Language) (w : Word) :
    {d r : ℕ} → Network G n d r → Fin r → Bool
  | _, _, .start => Fin.elim0
  | _, _, .layer a fs => fun i => Gate.value g w (value g w a) (fs i)

def Bounded (N : ℕ) : {d r : ℕ} → Network G n d r → Prop
  | _, _, .start => True
  | _, r, .layer a fs => Bounded N a ∧ r ≤ N ∧ ∀ i, (fs i).ports ≤ N

def size : {d r : ℕ} → Network G n d r → ℕ
  | _, _, .start => n
  | _, r, .layer a fs => size a + r + ∑ i, (fs i).ports

theorem size_le {a : Network G n d r} (ha : a.Bounded N) :
    a.size ≤ n + d*(N+N*N) := by
  induction a with
  | start => simp [size]
  | @layer d m r a fs ih =>
    obtain ⟨h,hr,hf⟩ := ha
    have ht := Finset.sum_le_card_nsmul Finset.univ (fun i => (fs i).ports) N
      (fun i _ => hf i)
    rw [Finset.card_univ,Fintype.card_fin,smul_eq_mul] at ht
    have hu := ht.trans (Nat.mul_le_mul_right _ hr)
    rw [size,Nat.succ_mul]
    specialize ih h
    omega

private def expandGate (t : Fin m → Circuit G n) : Gate G n m → Circuit G n
  | .const b => .const b
  | .input i => .input i
  | .neg j => .neg (t j)
  | .fan op k f => .fan op k (fun i => t (f i))

def expand : {d r : ℕ} → Network G n d r → Fin r → Circuit G n
  | _, _, .start => Fin.elim0
  | _, _, .layer a fs => fun i => expandGate (expand a) (fs i)

theorem expand_value (g : G → Language) (w : Word) (a : Network G n d r) (i : Fin r) :
    eval g w (a.expand i) = a.value g w i := by
  induction a with
  | start => exact Fin.elim0 i
  | layer a fs ih =>
    simp only [expand,value]
    cases fs i <;> simp only [expandGate,Gate.value,eval,ih]

theorem expand_fits {a : Network G n d r} (ha : a.Bounded N) (i : Fin r) :
    Fits N d (a.expand i) := by
  induction a with
  | start => exact Fin.elim0 i
  | layer a fs ih =>
    obtain ⟨h,_,hf⟩ := ha
    specialize hf i
    simp only [expand]
    generalize fs i = z at hf ⊢
    cases z with
    | const => exact .const
    | input => exact .input
    | neg => exact .neg (ih h _)
    | fan => exact .fan hf (fun _ => ih h _)

/-- Fixed width and depth bounds apply simultaneously to every input.
Each layer may route one source to any number of its ports. -/
def Decides (g : G → Language) (L : Language) : Prop :=
  ∃ (p : ℕ[X]) (d : ℕ), ∀ n, ∃ r, ∃ a : Network G n d r, ∃ i : Fin r,
    a.Bounded (p.eval n) ∧ ∀ w : Word, w.length = n → (a.value g w i = true ↔ L w)

theorem computes {g : G → Language} {L : Language} (h : Decides g L) : Computes g L := by
  obtain ⟨p,d,h⟩ := h
  choose r a i ha he using h
  refine ⟨p,d,fun n => (a n).expand (i n),fun n => expand_fits (ha n) _,fun w => ?_⟩
  rw [expand_value]
  exact he w.length w rfl

private def leaf : Circuit G n → Gate G n 0
  | .const b => .const b
  | .input i => .input i
  | _ => .const false

private def child (z : Circuit G n) (j : Fin (M+1)) : Circuit G n :=
  match z with
  | .neg c => c
  | .fan _ k f => if h : j.val < k then f ⟨j.val,h⟩ else .const false
  | _ => .const false

private theorem child_fits {c : Circuit G n} (hc : Fits M (d+1) c) (j : Fin (M+1)) :
    Fits M d (child c j) := by
  cases hc with
  | const | input => exact .const
  | neg h => exact h
  | fan _ h =>
    rw [child]
    split
    · exact h _
    · exact .const

private def top (M : ℕ) (i : Fin r) : Circuit G n → Gate G n (r*(M+1))
  | .const b => .const b
  | .input j => .input j
  | .neg _ => .neg (finProdFinEquiv (i,0))
  | .fan op k _ =>
    if h : k ≤ M then .fan op k (fun j => finProdFinEquiv (i,⟨j.val,by omega⟩))
    else .const false

private theorem top_ports (i : Fin r) (c : Circuit G n) (hm : M+1 ≤ N) :
    (top M i c).ports ≤ N := by
  cases c <;> simp only [top] <;> (try split) <;> simp only [Gate.ports] <;> omega

private theorem top_value {g : G → Language} {w : Word} {i : Fin r}
    {c : Circuit G n} (hc : Fits M (d+1) c) {x : Fin (r*(M+1)) → Bool}
    (hx : ∀ j : Fin (M+1), x (finProdFinEquiv (i,j)) = eval g w (child c j)) :
    (top M i c).value g w x = eval g w c := by
  cases hc with
  | const | input => rfl
  | neg => simp only [top,Gate.value,hx,child,eval]
  | fan hk _ =>
    rw [top,dif_pos hk,Gate.value,eval]
    apply congrArg (fun a => Op.eval g a _)
    funext j
    rw [hx,child,dif_pos j.isLt]

/-- Realize a batch of outputs in parallel. The M+1 slots per output
include a slot for a negation even when M is zero. -/
theorem realize (g : G → Language) (cs : Fin r → Circuit G n)
    (hc : ∀ i, Fits M d (cs i)) (hm : M+1 ≤ N) (hr : r*(M+1)^d ≤ N) :
    ∃ a : Network G n (d+1) r, a.Bounded N ∧ ∀ w i, a.value g w i = eval g w (cs i) := by
  induction d generalizing r with
  | zero =>
    refine ⟨.layer .start (fun i => leaf (cs i)),⟨trivial,by simpa using hr,?_⟩,?_⟩
    · intro i
      dsimp only
      generalize cs i = c
      cases c <;> simp only [leaf,Gate.ports] <;> omega
    · intro w i
      simp only [value]
      have h := hc i
      generalize cs i = c at h ⊢
      cases h <;> rfl
  | succ d ih =>
    let t := fun j : Fin (r*(M+1)) =>
      child (cs (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2
    rw [pow_succ',← Nat.mul_assoc] at hr
    obtain ⟨a,ha,he⟩ := ih t (fun j => child_fits (hc _) _) hr
    have hr' : r ≤ N := ((Nat.le_mul_of_pos_right _ (Nat.succ_pos M)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos M)))).trans hr
    refine ⟨.layer a (fun i => top M i (cs i)),⟨ha,hr',fun i => top_ports i _ hm⟩,?_⟩
    intro w i
    rw [value]
    apply top_value (hc i)
    intro j
    rw [he]
    simp only [t,Equiv.symm_apply_apply]

theorem decides_iff {g : G → Language} {L : Language} : Decides g L ↔ Computes g L := by
  refine ⟨computes,?_⟩
  rintro ⟨p,d,f,hf,he⟩
  refine ⟨p+1+(p+1)^d,d+1,fun n => ?_⟩
  have h : (p+1+(p+1)^d).eval n = p.eval n + 1 + (p.eval n+1)^d := by simp
  obtain ⟨a,ha,ha'⟩ := realize g (fun _ : Fin 1 => f n) (fun _ => hf n)
    (N := (p+1+(p+1)^d).eval n) (by rw [h]; omega) (by rw [h,one_mul]; omega)
  refine ⟨1,a,0,ha,fun w hw => ?_⟩
  subst n
  rw [ha']
  exact he w

end Network
end PlanarHgas.Circuits
