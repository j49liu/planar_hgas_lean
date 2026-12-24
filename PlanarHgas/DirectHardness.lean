import PlanarHgas.DirectCompile
import PlanarHgas.DirectGraph
import PlanarHgas.FOQuasiHard

/-! General direct-connection hardness. The source may be any
constant-depth polynomial-size threshold graph with a direct-connection
procedure. The reduction unrolls that graph and answers the resulting
tree queries by bit scans and calls to the same procedure. -/

namespace PlanarHgas.Circuits.FO.Relative
open BitWords FixedField Serial Polynomial

private theorem bounds {n M d : ℕ} {C : Circuit Unit n} (h : Fits M d C)
    (hn : n ≤ M) (hm : 1 ≤ M) (q : Request) (t : ℕ) (he : describes q t C) :
    q.path.length ≤ t+d ∧ q.arg ≤ M ∧
      ∀ j, t ≤ j → j < q.path.length → (Register.port j).value q ≤ M := by
  induction h generalizing t with
  | @const d b =>
    rw [describes] at he
    have := Bool.toNat_le b
    exact ⟨by omega,by omega,fun _ _ _ => by omega⟩
  | @input d i =>
    rw [describes] at he
    exact ⟨by omega,by omega,fun _ _ _ => by omega⟩
  | neg h ih =>
    rw [describes] at he
    split at he
    · exact ⟨by omega,by omega,fun _ _ _ => by omega⟩
    obtain ⟨hz,hc⟩ := he
    obtain ⟨hl,ha,hh⟩ := ih (t+1) hc
    refine ⟨by omega,ha,fun j hj hk => ?_⟩
    rcases hj.eq_or_lt with rfl|hj
    · omega
    · exact hh j hj hk
  | @fan d op r cs hr _ ih =>
    rw [describes] at he
    split at he
    · exact ⟨by omega,by omega,fun _ _ _ => by omega⟩
    split at he
    · rename_i hl
      obtain ⟨ht,ha,hh⟩ := ih ⟨_,hl⟩ (t+1) he
      refine ⟨by omega,ha,fun j hj hk => ?_⟩
      rcases hj.eq_or_lt with rfl|hj
      · omega
      · exact hh j hj hk
    · contradiction

private theorem polynomial_index (p : ℕ[X]) : Term root (fun w => p.eval w.length) := by
  induction p using Polynomial.induction_on' with
  | add p q ih ik =>
    simp only [eval_add]
    exact ih.add ik
  | monomial i c =>
    simp only [eval_monomial]
    exact (Term.const c).mul ((Term.var (show List.length ∈ root.vars from rfl)).pow i)

private theorem width (p : ℕ[X]) :
    ∃ k, ∀ n x, x ≤ p.eval n → x.size+1 ≤ (k+1)*(n.size+1) := by
  obtain ⟨k,hk⟩ := (polynomial_index p).cap 1
  refine ⟨k,fun n x hx => ?_⟩
  let w := List.replicate n false
  have hroot : Scoped root 1 w := by
    rintro _ (rfl : _ = List.length)
    change w.length < capacity w 1
    rw [capacity,pow_one]
    exact Nat.size_le.mp (by omega)
  have he := hk _ hroot
  change p.eval w.length < (2^(w.length.size+1))^k at he
  rw [← pow_mul,show w.length = n from List.length_replicate] at he
  have hs := Nat.size_le.mpr (hx.trans_lt he)
  rw [Nat.succ_mul,Nat.mul_comm k]
  omega

private theorem track_bounds (q : Request) (k : ℕ)
    (hu : q.arg.size+1 ≤ (k+1)*(q.n.size+1))
    (hv : ∀ j, j < q.path.length →
      ((Register.port j).value q).size+1 ≤ (k+1)*(q.n.size+1)) :
    FitsTracks (encode q) ((k+1)*(q.n.size+1)) := by
  simp only [FitsTracks,encode,length_natWord]
  refine ⟨Nat.le_mul_of_pos_left _ (Nat.succ_pos _),hu,?_⟩
  intro w hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hj
  simpa [length_natWord,Register.value,hj] using hv j hi

/-- Direct uniformity for arbitrary polynomial-size threshold graphs,
including circuits with shared subcircuits. -/
def Threshold (L : Language) :=
  ∃ (g : Graph) (u : Procedure), u.checks g.facts ∧ ∀ w, g.accepts w ↔ L w

/-- The target uses a tree, hence a simple address given by a sequence
of ports. The procedure is fixed across all lengths. -/
def Uniform (O L : Language) :=
  ∃ (f : ∀ n, Circuit Unit n) (p : ℕ[X]) (d k c : ℕ) (r : Code) (u : Procedure),
    (∀ n, Fits (p.eval n) d (f n)) ∧
    (∀ w : Word, Circuits.eval (fun _ => O) w (f w.length) = true ↔ L w) ∧
    (∀ q : Request, r.run u (encode q) = true ↔ describes q 0 (f q.n)) ∧
    (∀ q : Request, describes q 0 (f q.n) →
      q.path.length ≤ d ∧ FitsTracks (encode q) (k*(q.n.size+1))) ∧
    (∀ q : Request, FitsTracks (encode q) (k*(q.n.size+1)) →
      r.visits u (encode q) ≤ c*(q.n.size+1))

def Complete (O : Language) :=
  Uniform majority O ∧ ∀ L, Threshold L → Uniform O L

variable {F : Facts} {O L : Language}

theorem Uniform.computes (h : Uniform O L) : OracleAC0 O L := by
  obtain ⟨f,p,d,_,_,_,_,hf,he,_⟩ := h
  exact ⟨p,d,f,hf,he⟩

theorem of_serial (h : Serial.Direct O L) : Uniform O L := by
  obtain ⟨f,p,d,k,c,u,hf,he,hr,hk,hc⟩ := h
  let dummy : Procedure := ⟨1,0,0,fun _ => 0,fun _ _ => .inl false,0⟩
  exact ⟨f,p,d,k,c,.test u,dummy,hf,he,hr,hk,hc⟩

theorem of_test (h : Test F O root L) {u : Procedure} (hu : u.checks F) : Uniform O L := by
  obtain ⟨f,p,d,r,hf,he,hr⟩ := h.compiled
  obtain ⟨k,hk⟩ := width (p+X+1)
  obtain ⟨c,hc⟩ := r.linear u
  refine ⟨f,p,d,k+1,c*(k+2),r,u,hf,he,
    fun q => (r.correct hu q).trans (hr q),?_,?_⟩
  · intro q hq
    have hb := (hf q.n).mono
      (show p.eval q.n ≤ (p+X+1).eval q.n by simp; omega) le_rfl
    obtain ⟨hl,ha,hh⟩ := bounds hb (by simp; omega) (by simp) q 0 hq
    exact ⟨by simpa using hl,track_bounds q k (hk _ _ ha)
      (fun j hj => hk _ _ (hh j (Nat.zero_le _) hj))⟩
  · intro q hq
    apply (hc _ _ hq).trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [Nat.succ_mul (k+1)]; omega)

/-- The oracle simulation applies to arbitrary input graphs. It
requires no formula for their connection predicate. -/
theorem reduce (hs : Implements O) (h : Threshold L) : Uniform O L := by
  obtain ⟨g,u,hu,he⟩ := h
  exact of_test ((g.accepts_test hs).congr he) hu

theorem Threshold.uniform (h : Threshold L) : Uniform majority L :=
  reduce (fun hw => .oracle hw.length hw.bits) h

theorem complete (ht : Decides majority O) (hs : Implements O) : Complete O :=
  ⟨of_serial (direct_of_schema ht),fun _ => reduce hs⟩

theorem gas_complete {d : ℕ} (hd : Odd d) : Complete (FixedField.hgas d) :=
  complete (gas_uniform d) (implements_gas hd)

theorem hls_complete {d : ℕ} (hd : 0 < d) : Complete (FixedField.hls d) :=
  complete (hls_uniform d) (implements_shifted false d (Shifted.output_hls hd))

theorem centre_complete {d : ℕ} (hd : Odd d) : Complete (FixedField.centre d) :=
  complete (centre_uniform d) (implements_shifted true d (Shifted.output_centre hd))

theorem qhgas_uniform (p q δ : ℕ) : Uniform majority (FixedQuasi.qhgas p q δ) :=
  of_serial (direct_of_schema (FO.qhgas_uniform p q δ))

theorem qhgas_complete {p q δ n : ℕ} (hp : Odd p) (hq : Odd q) (hc : p.Coprime q)
    (he : p+q+δ = p*q*n) (hn : Even n) : Complete (FixedQuasi.qhgas p q δ) := by
  have hn' : 0 < n := by
    have := hp.pos
    by_contra! h
    rw [show n = 0 by omega,mul_zero] at he
    omega
  have hd : Odd (n-1) := Nat.Even.sub_odd hn' hn odd_one
  exact complete (FO.qhgas_uniform p q δ)
    (implements_qhgas hp hq hc (by rwa [Nat.sub_add_cancel hn']) hd)

end PlanarHgas.Circuits.FO.Relative
