import PlanarHgas.ShiftedPosition

/-! Each true output bit of a shifted reduction has a certificate of
at most two positive input bits. Index zero denotes the constant one.
These certificates give the AND gates of a depth-three construction. -/

namespace PlanarHgas.FixedField.Shifted

open BitWords

def active (w : Word) (i : ℕ) := i = 0 ∨ on w i

def Supported (p : Word → Prop) : Prop :=
  ∀ w, p w → ∃ i ≤ w.length, ∃ j ≤ w.length, active w i ∧ active w j ∧
    ∀ v, v.length = w.length → active v i → active v j → p v

private theorem active_on {w : Word} {i : ℕ} (hi : 1 ≤ i) (h : active w i) : on w i :=
  h.resolve_left (by omega)

private theorem a_supported (k y : ℕ) : Supported (fun w => aPos w k y) := by
  rintro w ⟨i,hi,hp,hv,he⟩
  refine ⟨i,hi,0,Nat.zero_le _,Or.inr hv,Or.inl rfl,fun v hl hv' _ => ?_⟩
  exact ⟨i,hl.symm ▸ hi,hp,active_on hp hv',by rw [hl,he]⟩

private theorem b_supported (k t y : ℕ) : Supported (fun w => bPos w k t y) := by
  intro w hw
  rcases hw with hl | hm | ⟨hh,i,hi,j,hj,hp,hij,hv,he⟩
  · refine ⟨0,Nat.zero_le _,0,Nat.zero_le _,Or.inl rfl,Or.inl rfl,fun v hv _ _ => ?_⟩
    simp only [bPos,hv]
    exact Or.inl hl
  · refine ⟨0,Nat.zero_le _,0,Nat.zero_le _,Or.inl rfl,Or.inl rfl,fun v hv _ _ => ?_⟩
    simp only [bPos,hv]
    exact Or.inr (Or.inl hm)
  · refine ⟨i,hi,0,Nat.zero_le _,Or.inr hv,Or.inl rfl,fun v hl hv' _ => ?_⟩
    simp only [bPos,hl]
    exact Or.inr (Or.inr ⟨hh,i,hi,j,hj,hp,hij,active_on (by omega) hv',he⟩)

private theorem square_supported (k y : ℕ) : Supported (fun w => aSquarePos w k y) := by
  rintro w ⟨i,hi,j,hj,hp,hij,hu,hv,he⟩
  refine ⟨i,hi,j,hj,Or.inr hu,Or.inr hv,fun v hl hu' hv' => ?_⟩
  simp only [aSquarePos,hl]
  exact ⟨i,hi,j,hj,hp,hij,active_on hp hu',active_on (hp.trans hij) hv',he⟩

private theorem mag_supported (k t y : ℕ) (e : Entry) :
    Supported (fun w => mag w k t y e) := by
  intro w hw
  have fixed (h : ∀ v : Word, v.length = w.length → mag v k t y e) :
      ∃ i ≤ w.length, ∃ j ≤ w.length, active w i ∧ active w j ∧
        ∀ v, v.length = w.length → active v i → active v j → mag v k t y e :=
    ⟨0,Nat.zero_le _,0,Nat.zero_le _,Or.inl rfl,Or.inl rfl,fun v hv _ _ => h v hv⟩
  cases e with
  | zero => exact hw.elim
  | one => exact fixed (fun _ _ => hw)
  | u | minusU =>
    obtain ⟨hn,hl|⟨r,hr,he,ha⟩⟩ := hw
    · apply fixed
      intro v hv
      simp only [mag,uPos,hv]
      exact ⟨hn,Or.inl hl⟩
    · obtain ⟨i,hi,j,hj,hu,hv,hs⟩ := a_supported k r w ha
      refine ⟨i,hi,j,hj,hu,hv,fun v h h1 h2 => ?_⟩
      simp only [mag,uPos,h]
      exact ⟨hn,Or.inr ⟨r,hr,he,hs v h h1 h2⟩⟩
  | minusV =>
    rcases hw with he | ⟨hn,⟨hl,hc|⟨r,hr,he,hb⟩⟩|⟨r,hr,he,ha⟩⟩
    · apply fixed
      intro v hv
      simp only [mag,vPos,hv]
      exact Or.inl he
    · apply fixed
      intro v hv
      simp only [mag,vPos,hv]
      exact Or.inr ⟨hn,Or.inl ⟨hl,Or.inl hc⟩⟩
    · obtain ⟨i,hi,j,hj,hu,hv,hs⟩ := b_supported k t r w hb
      refine ⟨i,hi,j,hj,hu,hv,fun v h h1 h2 => ?_⟩
      simp only [mag,vPos,h]
      exact Or.inr ⟨hn,Or.inl ⟨hl,Or.inr ⟨r,hr,he,hs v h h1 h2⟩⟩⟩
    · obtain ⟨i,hi,j,hj,hu,hv,hs⟩ := square_supported k r w ha
      refine ⟨i,hi,j,hj,hu,hv,fun v h h1 h2 => ?_⟩
      simp only [mag,vPos,h]
      exact Or.inr ⟨hn,Or.inr ⟨r,hr,he,hs v h h1 h2⟩⟩

theorem mark_supported (mode : Bool) (d z : ℕ) :
    Supported (fun w => mark mode d w z) := by
  rintro w ⟨a,ha,k,hk,m,hm,t,ht,hp,u,hu,r,hr,row,den,hz,hb⟩
  have hs : ∀ v : Word, v.length = w.length → signedBit v k t r (entry mode d row u den) →
      mark mode d v z := by
    intro v hv h
    simp only [mark,hv]
    exact ⟨a,ha,k,hk,m,hm,t,ht,hp,u,hu,r,hr,row,den,hz,h⟩
  rcases hb with h | ⟨y,hy,he,h⟩
  · exact ⟨0,Nat.zero_le _,0,Nat.zero_le _,Or.inl rfl,Or.inl rfl,
      fun v hv _ _ => hs v hv (Or.inl h)⟩
  obtain ⟨i,hi,j,hj,hi',hj',hh⟩ := mag_supported k t y _ w h
  exact ⟨i,hi,j,hj,hi',hj',fun v hv h1 h2 => hs v hv (Or.inr ⟨y,hy,he,hh v hv h1 h2⟩)⟩

/-- Test a pair of possible witnesses on the word having just those
bits set. The choice of pairs now depends only on positions and length. -/
def probe (n i j : ℕ) : Word :=
  List.ofFn (fun r : Fin n => decide (r.val + 1 = i ∨ r.val + 1 = j))

private theorem probe_on {n i j r : ℕ} (hr : r ≤ n) :
    active (probe n i j) r ↔ r = 0 ∨ r = i ∨ r = j := by
  cases r with
  | zero => simp [active]
  | succ r =>
    simp [active,on,probe,bitAt,Nat.lt_of_succ_le hr]

theorem probe_iff {p : Word → Prop} (hp : Supported p) (w : Word) :
    p w ↔ ∃ i ≤ w.length, ∃ j ≤ w.length, active w i ∧ active w j ∧ p (probe w.length i j) := by
  constructor
  · intro h
    obtain ⟨i,hi,j,hj,hi',hj',hs⟩ := hp w h
    exact ⟨i,hi,j,hj,hi',hj',hs _ List.length_ofFn ((probe_on hi).mpr (by simp))
      ((probe_on hj).mpr (by simp))⟩
  · rintro ⟨i,_,j,_,hi,hj,h⟩
    obtain ⟨a,ha,b,hb,ha',hb',hs⟩ := hp _ h
    have hl : (probe w.length i j).length = w.length := List.length_ofFn
    have ht (r) (hr : r ≤ (probe w.length i j).length) (h' : active (probe w.length i j) r) :
        active w r := by
      rcases (probe_on (hr.trans_eq hl)).mp h' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact hi
      · exact hj
    exact hs w hl.symm (ht _ ha ha') (ht _ hb hb')

end PlanarHgas.FixedField.Shifted
