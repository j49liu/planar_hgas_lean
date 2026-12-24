import PlanarHgas.FOSchema

/-! Constant-depth uniformity by fixed FO[order,BIT] schemas. All
circuits in a family are generated from the length alone. We count
every copy of every subcircuit in the generated family. -/

namespace PlanarHgas.Circuits.FO

open BitWords FixedField Polynomial

variable {A : Type} {Γ : Context A} {O L : Language} {D : Family A} {d : ℕ}

private noncomputable def capPoly (k : ℕ) : ℕ[X] := ((X+X+1)*C 2)^k

private theorem cap_le (w : Word) (k : ℕ) : capacity w k ≤ (capPoly k).eval w.length := by
  simpa [capPoly] using capacity_le w k

theorem Schema.bound (h : Schema Γ D) (k : ℕ) :
    ∃ (p : ℕ[X]) (d : ℕ), ∀ a, Scoped Γ k a →
      Fits (p.eval (Γ.input a).length) d (D a (Γ.input a).length) := by
  induction h generalizing k with
  | eq | lt | bit => exact ⟨0,0,fun _ _ => .const⟩
  | read =>
    refine ⟨0,0,fun a _ => ?_⟩
    simp only [readGate]
    split
    · exact .input
    · exact .const
  | neg _ ih =>
    obtain ⟨p,d,hp⟩ := ih k
    exact ⟨p,d+1,fun a ha => .neg (hp a ha)⟩
  | and _ _ ih ik =>
    obtain ⟨p,d,hp⟩ := ih k
    obtain ⟨q,e,hq⟩ := ik k
    refine ⟨p+q+C 2,d+e+1,fun a ha => .fan (by simp) ?_⟩
    intro i
    split
    · exact (hp a ha).mono (by simp only [eval_add,eval_C]; omega) (by omega)
    · exact (hq a ha).mono (by simp only [eval_add,eval_C]; omega) (by omega)
  | any t _ ih =>
    obtain ⟨p,d,hp⟩ := ih (k+t)
    refine ⟨capPoly t+p,d+1,fun a ha => ?_⟩
    rw [eval_add]
    exact .fan ((cap_le _ t).trans (Nat.le_add_right _ _))
      (fun i => (hp _ (ha.extend (i := t) i.isLt)).mono (Nat.le_add_left _ _) le_rfl)
  | oracle h _ ih =>
    obtain ⟨t,ht⟩ := h.term.cap k
    obtain ⟨p,d,hp⟩ := ih (k+t)
    refine ⟨capPoly t+p,d+1,fun a ha => ?_⟩
    rw [eval_add]
    exact .fan ((ht a ha).le.trans ((cap_le _ t).trans (Nat.le_add_right _ _)))
      (fun i => (hp _ (ha.extend (i.isLt.trans (ht a ha)))).mono (Nat.le_add_left _ _) le_rfl)

private theorem root_scope (w : Word) : Scoped root 1 w := by
  rintro _ (rfl : _ = List.length)
  change w.length < capacity w 1
  rw [capacity,pow_one]
  exact Nat.size_le.mp (by omega)

theorem root_tuples_iff : Tuples O root L ↔ BITUniform O L := by
  refine ⟨fun h => h.bare (.var rfl),?_⟩
  intro h
  obtain ⟨q,hq,he⟩ := Bare.tuples h 1
  exact hq.congr (fun w => he w (root_scope w))

def circuitAt (D : Family Word) (n : ℕ) := D (List.replicate n false) n

theorem Schema.at_length {D : Family Word} (h : Schema root D) (w : Word) :
    circuitAt D w.length = D w w.length := by
  apply h.independent
  rintro _ (rfl : _ = List.length)
  exact List.length_replicate

theorem Schema.resources {D : Family Word} (h : Schema root D) :
    ∃ (p q : ℕ[X]) (d : ℕ), ∀ n, Fits (p.eval n) d (circuitAt D n) ∧
      nodes (circuitAt D n) ≤ q.eval n := by
  obtain ⟨p,d,hp⟩ := h.bound 1
  refine ⟨p,(p+C 2)^d,d,fun n => ?_⟩
  have hf := hp (List.replicate n false) (root_scope _)
  change Fits (p.eval (List.replicate n false).length) d
    (D (List.replicate n false) (List.replicate n false).length) at hf
  rw [List.length_replicate] at hf
  exact ⟨hf,by simpa [circuitAt] using hf.nodes_le⟩

def Decides (O L : Language) : Prop :=
  ∃ D : Family Word, Schema root D ∧
    ∀ w : Word, Circuits.eval (fun _ => O) w (circuitAt D w.length) = true ↔ L w

theorem decides_iff : Decides O L ↔ Tuples O root L := by
  constructor
  · rintro ⟨D,hD,he⟩
    refine (hD.tuples O).congr (fun w => ?_)
    have hw := he w
    rw [hD.at_length] at hw
    exact hw
  · intro h
    obtain ⟨D,hD,he⟩ := h.schema
    exact ⟨D,hD,fun w => by rw [hD.at_length]; exact he w⟩

theorem Decides.computes (h : Decides O L) : OracleAC0 O L := by
  obtain ⟨D,hD,he⟩ := h
  obtain ⟨p,_,d,hp⟩ := hD.resources
  exact ⟨p,d,circuitAt D,fun n => (hp n).1,he⟩

def Hard (O : Language) : Prop := ∀ L, Decides majority L → Decides O L

theorem BITHard.hard (h : BITHard O) : Hard O :=
  fun L hL => decides_iff.mpr (root_tuples_iff.mpr
    (h L (root_tuples_iff.mp (decides_iff.mp hL))))

theorem gas_hard (hd : Odd d) : Hard (hgas d) := (gas_bit_hard hd).hard

theorem hls_hard (hd : 0 < d) : Hard (hls d) := (hls_bit_hard hd).hard

theorem centre_hard (hd : Odd d) : Hard (centre d) := (centre_bit_hard hd).hard

/-- Free addresses range over any prescribed tuple width. -/
theorem gas_ports (d k : ℕ) :
    ∃ (len one : Word × ℕ → Prop) (copy : (Word × ℕ) × ℕ → Prop),
      Tuples (fun _ => False) root.up len ∧
      Tuples (fun _ => False) root.up one ∧
      Tuples (fun _ => False) root.up.up copy ∧
      ∀ (w : Word) j, j < capacity w k →
        (len (w,j) ↔ j = (project d w).length) ∧
        (one (w,j) ↔ j < FixedField.size d (pad w.length) ∧ wire d w.length j = .fixed true) ∧
        ∀ i : Fin w.length, copy ((w,j),i.val) ↔
          j < FixedField.size d (pad w.length) ∧ wire d w.length j = .source i := by
  obtain ⟨hl,h₁,hc⟩ := gas_selection d (fun _ => False)
  obtain ⟨_,hl,he⟩ := hl.tuples (1+k)
  obtain ⟨_,h₁,hf⟩ := h₁.tuples (1+k)
  obtain ⟨_,hc,hg⟩ := hc.tuples (1+k+1)
  refine ⟨_,_,_,hl,h₁,hc,fun w j hj => ?_⟩
  have hw := (root_scope w).extend (i := k) hj
  refine ⟨he _ hw,(hf _ hw).trans (Position.one_iff d w.length j),fun i => ?_⟩
  have hi : i.val < capacity w 1 :=
    i.isLt.trans (root_scope w List.length rfl)
  exact (hg _ (hw.extend (i := 1) hi)).trans (Position.source_iff d w.length j i)

theorem shifted_ports (mode : Bool) (d k : ℕ) :
    ∃ (len bit : Word × ℕ → Prop), Tuples (fun _ => False) root.up len ∧
      Tuples (fun _ => False) root.up bit ∧
      ∀ (w : Word) j, j < capacity w k →
        (len (w,j) ↔ j = (Shifted.output mode d w).length) ∧
        (bit (w,j) ↔ bitAt (Shifted.output mode d w) j = true) := by
  obtain ⟨hl,hb⟩ := shifted_selection mode d (fun _ => False)
  obtain ⟨_,hl,he⟩ := hl.tuples (1+k)
  obtain ⟨_,hb,hf⟩ := hb.tuples (1+k)
  refine ⟨_,_,hl,hb,fun w j hj => ?_⟩
  have hw := (root_scope w).extend (i := k) hj
  exact ⟨he _ hw,hf _ hw⟩

end PlanarHgas.Circuits.FO
