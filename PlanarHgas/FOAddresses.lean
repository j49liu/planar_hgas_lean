import PlanarHgas.DirectHardness
import PlanarHgas.BitNumbers

/-! A bounded front end for the direct-connection procedure. The length
track encodes n canonically. An address may have any number of tracks,
each with arbitrary high zero padding. The front end rejects excess
tracks and overlong words by inspecting bounded prefixes. Within those
limits it normalizes binary addresses before calling the procedure. -/

namespace PlanarHgas.Circuits.FO.Relative
open BitWords Serial Polynomial

structure Address where
  path : List Word
  kind : Kind
  arg : Word

namespace Address

def request (x : Address) (n : ℕ) : Request :=
  ⟨n,x.path.map magnitude,x.kind,magnitude x.arg⟩

def ofRequest (q : Request) : Address :=
  ⟨q.path.map natWord,q.kind,natWord q.arg⟩

theorem roundtrip (q : Request) : (ofRequest q).request q.n = q := by
  simp [request,ofRequest,List.map_map,Function.comp_def,magnitude_natWord]

def Within (x : Address) (d m : ℕ) :=
  x.path.length ≤ d ∧ x.arg.length ≤ m ∧ ∀ w ∈ x.path, w.length ≤ m

/-- Probe at most d+1 presence tags and m+1 cells of each of at most
d+1 tracks. None of the tests needs to find the end of a long word. -/
def check (x : Address) (d m : ℕ) : Bool :=
  x.path[d]?.isNone && x.arg[m]?.isNone && (x.path.take d).all fun w => w[m]?.isNone

theorem check_iff (x : Address) (d m : ℕ) : x.check d m = true ↔ x.Within d m := by
  simp only [check,Within,Bool.and_eq_true,List.all_eq_true]
  by_cases h : x.path.length ≤ d
  · simp [h,List.take_of_length_le h]
  · simp [h]

/-- Scan backwards across the high zeros and retain the remaining
prefix. All words use the least significant bit first. -/
def trim : Word → Word
  | [] => []
  | b::w =>
    let t := trim w
    if !b && t.isEmpty then [] else b::t

private theorem trim_bits (w : Word) : trim w = (magnitude w).bits := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change trim (b::w) = (Nat.bit b (magnitude w)).bits
    rw [trim,ih]
    by_cases hz : magnitude w = 0
    · rw [hz]
      cases b <;> rfl
    have hn : (magnitude w).bits ≠ [] := by
      intro he
      have hh := magnitude_natWord (magnitude w)
      rw [natWord,he] at hh
      exact hz hh.symm
    rw [Nat.bits_append_bit _ _ (fun e => (hz e).elim)]
    simp [hn]

def normalize (w : Word) := trim w ++ [false]

theorem normalize_eq (w : Word) : normalize w = natWord (magnitude w) := by
  rw [normalize,natWord,trim_bits]

theorem normalize_length (w : Word) : (normalize w).length ≤ w.length + 1 := by
  rw [normalize_eq,length_natWord]
  exact Nat.succ_le_succ (Nat.size_le.mpr (magnitude_bound w))

def prepare (x : Address) (len : Word) : Tracks :=
  ⟨len,x.path.map normalize,x.kind,normalize x.arg⟩

theorem prepare_eq (x : Address) (n : ℕ) :
    x.prepare (natWord n) = encode (x.request n) := by
  simp [prepare,encode,request,List.map_map,Function.comp_def,normalize_eq]

theorem prepare_fits {x : Address} {d m : ℕ} {len : Word}
    (h : x.Within d m) (hl : len.length ≤ m) :
    FitsTracks (x.prepare len) (m+1) := by
  refine ⟨hl.trans (Nat.le_succ _),(normalize_length _).trans (Nat.succ_le_succ h.2.1),?_⟩
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact (normalize_length _).trans (Nat.succ_le_succ (h.2.2 v hv))

def answer (r : Code) (u : Procedure) (d k : ℕ) (len : Word) (x : Address) : Bool :=
  if x.check d (k*len.length) then r.run u (x.prepare len) else false

/-- Count the scans of the length tape, presence tags, and bounded
prefixes in both directions. Oversized words incur no suffix charge. -/
def probes (d m : ℕ) (x : Address) :=
  2*(m+1) + 2*(d+1) +
    ((x.arg :: x.path.take d).map (fun w => 2*(min w.length m+1))).sum

/-- On successful probes, scan the address words and copy their
canonical forms. Include the end cells and rewinds of both tapes. -/
def copies (x : Address) :=
  ((x.arg :: x.path).map (fun w => 2*(w.length+1)+2*((normalize w).length+1))).sum

private theorem sum_bound (ws : List Word) (f : Word → ℕ) (b : ℕ)
    (h : ∀ w ∈ ws, f w ≤ b) : (ws.map f).sum ≤ ws.length * b := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun u hu => h u (by simp [hu]))) (h w (by simp))

private theorem probes_le (x : Address) (d m : ℕ) :
    probes d m x ≤ 6*((d+1)*(m+1)) := by
  let f (w : Word) := 2*(min w.length m+1)
  have hs := sum_bound (x.arg :: x.path.take d) f (2*(m+1)) (by
    intro w _; unfold f; omega)
  have hl : (x.arg :: x.path.take d).length ≤ d+1 := by simp
  have hc := hs.trans (Nat.mul_le_mul_right _ hl)
  rw [Nat.mul_left_comm] at hc
  have : m+1 ≤ (d+1)*(m+1) := Nat.le_mul_of_pos_left (m+1) (Nat.succ_pos d)
  have : d+1 ≤ (d+1)*(m+1) := Nat.le_mul_of_pos_right (d+1) (Nat.succ_pos m)
  unfold probes
  unfold f at hc
  omega

private theorem copies_le {x : Address} {d m : ℕ} (hx : x.Within d m) :
    copies x ≤ 6*((d+1)*(m+1)) := by
  rw [← Nat.mul_left_comm]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ hx.1))
  apply sum_bound
  intro w hw
  have hl : w.length ≤ m := by
    rcases List.mem_cons.mp hw with rfl|h
    · exact hx.2.1
    · exact hx.2.2 w h
  have := normalize_length w
  omega

def visits (r : Code) (u : Procedure) (d k : ℕ) (len : Word) (x : Address) :=
  probes d (k*len.length) x +
    if x.check d (k*len.length) then copies x + r.visits u (x.prepare len) else 0

theorem linear (r : Code) (u : Procedure) (d k : ℕ) (hk : 1 ≤ k) :
    ∃ c, ∀ n x, visits r u d k (natWord n) x ≤ c*(n.size+1) := by
  obtain ⟨b,hb⟩ := r.linear u
  refine ⟨(12*(d+1)+b)*(k+2),fun n x => ?_⟩
  rw [visits,← length_natWord, Nat.mul_assoc (12*(d+1)+b),Nat.add_mul (12*(d+1))]
  have hn : 1 ≤ (natWord n).length := by rw [length_natWord]; omega
  have hw : k*(natWord n).length + 2 ≤ (k+2)*(natWord n).length := by
    rw [Nat.add_mul]
    omega
  have hp := probes_le x d (k*(natWord n).length)
  have hc := Nat.mul_le_mul_left (d+1) ((Nat.le_succ _).trans hw)
  rw [Nat.mul_assoc 12]
  split
  · rename_i he
    have hf := (check_iff _ _ _).mp he
    have := copies_le hf
    have := (hb _ _ (prepare_fits (len := natWord n) hf
      (Nat.le_mul_of_pos_left _ hk))).trans (Nat.mul_le_mul_left _ hw)
    omega
  · omega

end Address

/-- Both the decision and time bound now quantify over every binary
address, with an explicit answer for out-of-format requests. -/
def Addressed (O L : Language) :=
  ∃ (f : ∀ n, Circuit Unit n) (p : ℕ[X]) (d k c : ℕ) (r : Code) (u : Procedure),
    (∀ n, Fits (p.eval n) d (f n)) ∧
    (∀ w : Word, Circuits.eval (fun _ => O) w (f w.length) = true ↔ L w) ∧
    (∀ q : Request, Address.answer r u d k (natWord q.n) (.ofRequest q) = true ↔
      describes q 0 (f q.n)) ∧
    (∀ n x, Address.answer r u d k (natWord n) x = true ↔
      x.Within d (k*(n.size+1)) ∧ describes (x.request n) 0 (f n)) ∧
    ∀ n x, Address.visits r u d k (natWord n) x ≤ c*(n.size+1)

theorem Uniform.addressed {O L : Language} (h : Uniform O L) : Addressed O L := by
  obtain ⟨f,p,d,k,_,r,u,hf,he,hr,hk,_⟩ := h
  obtain ⟨c,hc⟩ := Address.linear r u d (k+1) (by omega)
  have ha (n : ℕ) (x : Address) :
      Address.answer r u d (k+1) (natWord n) x = true ↔
      x.Within d ((k+1)*(n.size+1)) ∧ describes (x.request n) 0 (f n) := by
    simp [Address.answer,Address.prepare_eq,Address.check_iff,length_natWord,hr,Address.request]
  refine ⟨f,p,d,k+1,c,r,u,hf,he,?_,ha,hc⟩
  intro q
  rw [ha,Address.roundtrip,and_iff_right_iff_imp]
  intro ht
  obtain ⟨hd,_,harg,hpath⟩ := hk q ht
  have hw := Nat.mul_le_mul_right (q.n.size+1) (Nat.le_succ k)
  exact ⟨by simpa [Address.ofRequest] using hd,harg.trans hw,
    fun w h => (hpath w h).trans hw⟩

theorem addressed_of_schema {O L : Language} (h : Decides O L) : Addressed O L :=
  (of_serial (direct_of_schema h)).addressed

end PlanarHgas.Circuits.FO.Relative
