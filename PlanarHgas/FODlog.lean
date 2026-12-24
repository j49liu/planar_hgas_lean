import PlanarHgas.FODirect

/-! Logarithmic time for direct connections of the actual generated
circuits. The bound applies to all queries of the prescribed width,
including invalid paths. Every true direct-connection fact fits in
the prescribed number of tracks and bits per track. -/

namespace PlanarHgas.Circuits.FO.Serial

open BitWords FixedField Polynomial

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

def Direct (O L : Language) : Prop :=
  ∃ (f : ∀ n, Circuit Unit n) (p : ℕ[X]) (d k c : ℕ) (u : Program),
    (∀ n, Fits (p.eval n) d (f n)) ∧
    (∀ w : Word, Circuits.eval (fun _ => O) w (f w.length) = true ↔ L w) ∧
    (∀ q : Request, u.run (encode q) = true ↔ describes q 0 (f q.n)) ∧
    (∀ q : Request, describes q 0 (f q.n) →
      q.path.length ≤ d ∧ FitsTracks (encode q) (k*(q.n.size+1))) ∧
    (∀ q : Request, FitsTracks (encode q) (k*(q.n.size+1)) →
      u.visits (encode q) ≤ c*(q.n.size+1))

theorem direct_of_schema {O L : Language} (h : Decides O L) : Direct O L := by
  obtain ⟨D,hD,he⟩ := h
  obtain ⟨p,_,d,hp⟩ := hD.resources
  obtain ⟨k,hk⟩ := width (p+X+1)
  obtain ⟨u,hu⟩ := direct hD
  obtain ⟨c,hc⟩ := u.linear
  refine ⟨circuitAt D,p,d,k+1,c*(k+2),u,fun n => (hp n).1,he,hu,?_,?_⟩
  · intro q hq
    have hb := (hp q.n).1.mono
      (show p.eval q.n ≤ (p+X+1).eval q.n by simp; omega) le_rfl
    obtain ⟨hl,ha,hh⟩ := bounds hb (by simp; omega) (by simp) q 0 hq
    exact ⟨by simpa using hl,track_bounds q k (hk _ _ ha)
      (fun j hj => hk _ _ (hh j (Nat.zero_le _) hj))⟩
  · intro q hq
    apply (hc _ _ hq).trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [Nat.succ_mul (k+1)]; omega)

theorem gas (d : ℕ) : Direct majority (FixedField.hgas d) :=
  direct_of_schema (gas_uniform d)

theorem hls (d : ℕ) : Direct majority (FixedField.hls d) :=
  direct_of_schema (hls_uniform d)

theorem centre (d : ℕ) : Direct majority (FixedField.centre d) :=
  direct_of_schema (centre_uniform d)

theorem reduce {O L : Language} (h : Hard O) (hs : Decides majority L) : Direct O L :=
  direct_of_schema (h L hs)

end PlanarHgas.Circuits.FO.Serial
