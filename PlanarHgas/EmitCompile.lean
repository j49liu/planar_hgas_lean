import PlanarHgas.SlpCompile

/-! Keep a vector of integer register addresses during rational compilation.
An old address is read directly, without traversing earlier circuit gates. -/

namespace PlanarHgas.Slp.Emit

private structure Addresses (n : ℕ) where
  size : ℕ
  code : Program size
  addr : Vector (ℕ × ℕ) (n + 1)

variable {n : ℕ}

private def index (n i : ℕ) : Fin (n + 1) :=
  if h : i < n + 1 then ⟨i,h⟩ else 0

private def unpack (n : ℕ) (a : ℕ × ℕ) : Pair n := ⟨index n a.1, index n a.2⟩

private def pack (p : Pair n) : ℕ × ℕ := (p.num, p.den)

private theorem unpack_pack (p : Pair n) : unpack n (pack p) = p := by
  simp [pack, unpack, index]

private theorem unpack_keep (p : Pair n) (k : ℕ) :
    unpack (n+k) (pack p) = p.keep k := by
  simp [pack, unpack, index, Pair.keep, Program.keep,
    (show p.num.val < n+k+1 by omega), (show p.den.val < n+k+1 by omega)]

private def Addresses.read (b : Addresses n) (i : Fin (n+1)) : Pair b.size :=
  unpack b.size b.addr[i.val]

private def Addresses.forget (b : Addresses n) : Compilation n :=
  ⟨b.size, b.code, b.read⟩

private def Addresses.append (b : Addresses n) (op : RatOp) (i j : Fin (n+1)) : Addresses (n+1) :=
  ⟨b.size + op.cost, op.emit b.code (b.read i) (b.read j),
    b.addr.push (pack (op.result b.size))⟩

private def compileFast : {n : ℕ} → Circuit n → Addresses n
  | _, .one => ⟨0, .one, Vector.singleton (0,0)⟩
  | _, .step p op i j => (compileFast p).append op i j

private theorem packed (p : Circuit n) (i : Fin (n+1)) :
    (compileFast p).addr[i.val] = pack ((compileFast p).read i) := by
  induction p with
  | one =>
    have h : i = 0 := by omega
    subst i; rfl
  | @step m p op a b ih =>
    induction i using Fin.lastCases with
    | last =>
      simp only [compileFast, Addresses.append, Addresses.read, Fin.val_last,
        Vector.getElem_push_eq, unpack_pack]
    | cast i =>
      simp only [compileFast, Addresses.append, Addresses.read, Fin.val_castSucc,
        Vector.getElem_push_lt i.isLt]
      rw [ih i, unpack_keep]
      rfl

private theorem forget_compile (p : Circuit n) : (compileFast p).forget = p.compile := by
  induction p with
  | one =>
    simp only [compileFast, Addresses.forget, Circuit.compile]
    congr 1
    funext i
    have h : i = 0 := by omega
    subst i; rfl
  | @step m p op a b ih =>
    rw [Circuit.compile, ← ih]
    simp only [compileFast, Addresses.append, Addresses.forget]
    congr 1
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [Addresses.read, Fin.val_last, Vector.getElem_push_eq,
        unpack_pack, Fin.lastCases_last]
    | cast i =>
      rw [Fin.lastCases_castSucc]
      conv => lhs; unfold Addresses.read
      simp only [Fin.val_castSucc, Vector.getElem_push_lt i.isLt]
      rw [packed p i, unpack_keep]

def compile (p : Circuit n) : Compilation n := (compileFast p).forget

theorem compile_eq (p : Circuit n) : compile p = p.compile := forget_compile p

def compiledQuery (p : Circuit n) (q : ℕ) (σ : ℤ) : Σ m, Program m :=
  let b := compile p
  let w := b.wires (Fin.last n)
  ⟨_, b.code.query w.num w.den q σ⟩

theorem compiledQuery_eq (p : Circuit n) (q : ℕ) (σ : ℤ) :
    compiledQuery p q σ = ⟨_, p.query q σ⟩ := by
  rw [compiledQuery, compile_eq]
  rfl

end PlanarHgas.Slp.Emit
