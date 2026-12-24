import PlanarHgas.DTime

/-! Closure rules at a fixed counting depth. -/
namespace PlanarHgas.BitModel
open BitWords Polynomial

theorem powMod_fp : FP (fun t : ℕ × ℕ × ℕ => t.1 ^ t.2.1 % max t.2.2 1) := by
  apply (squares_fp.comp (FP.id.fst.pair
    (FP.id.snd.snd.pair (FP.natWord.comp FP.id.snd.fst)))).congr
  simp [CHR.squares_spec,magnitude_natWord]

instance : Codec Word := ⟨_,_,FP.id,FP.id,fun _ => rfl⟩

instance : Codec ℕ :=
  ⟨_,_,FP.natWord,FP.magnitude,magnitude_natWord⟩

variable {A B : Type} [Width A] [Width B] {d : ℕ}

instance [Codec A] [Codec B] : Codec (A × B) := by
  obtain ⟨u,v,hu,hv,e⟩ := Codec.roundtrip (A := A)
  obtain ⟨i,j,hi,hj,l⟩ := Codec.roundtrip (A := B)
  have t := unpack_fp.getD (.const [])
  refine ⟨_,_,pack_fp.comp ((hu.comp FP.id.fst).cons ((hi.comp FP.id.snd).cons (.const []))),
    (hv.comp ((t.getElem? (.const 0)).getD (.const []))).pair
      (hj.comp ((t.getElem? (.const 1)).getD (.const []))),?_⟩
  simp [unpack_pack,e,l]


theorem DTime.output {f : A → B} (h : DTime d f) :
    ∃ p : ℕ[X], ∀ a, bits (f a) ≤ p.eval (bits a) := by
  induction h with
  | fp hf => exact hf.output
  | comp _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨p.comp q,fun x => by
      rw [eval_comp]; exact (hp _).trans (poly_mono _ (hq x))⟩
  | pair _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨p+q,fun x => by rw [eval_add]; exact Nat.add_le_add (hp x) (hq x)⟩
  | iterate _ _ _ q hq _ _ => exact ⟨q,fun x => hq x _ le_rfl⟩
  | majority => exact ⟨C 1,fun _ => by rw [eval_C]; exact le_rfl⟩

theorem DTime.promote {f : A → B} (h : DTime d f) : DTime (d+1) f := by
  induction h with
  | fp h => exact .fp h
  | comp _ _ ih ik => exact ih.comp ik
  | pair _ _ ih ik => exact ih.pair ik
  | iterate hn _ _ q hq hz hf => exact .iterate hn hz hf q hq
  | majority hk _ ih => exact .majority hk ih

end PlanarHgas.BitModel
