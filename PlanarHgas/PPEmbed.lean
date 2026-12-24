import PlanarHgas.PPLevel
import PlanarHgas.CHClassification

/-! One lower-level oracle suffices for each PP step. Each oracle sees
a single binary word. The reduction from a typed input is total even
for malformed query words. -/
namespace PlanarHgas.BitModel.PP
open BitWords

def encode (t : Branch) : Word := pack [t.1,natWord t.2]

def decode (w : Word) : Branch :=
  let xs := (unpack w).getD []
  (xs[0]?.getD [],magnitude (xs[1]?.getD []))

theorem encode_fp : FP encode :=
  pack_fp.comp (FP.id.fst.cons ((FP.natWord.comp FP.id.snd).cons (.const [])))

theorem decode_fp : FP decode := by
  have t := unpack_fp.getD (.const [])
  exact ((t.getElem? (.const 0)).getD (.const [])).pair
    (FP.magnitude.comp ((t.getElem? (.const 1)).getD (.const [])))

theorem decode_encode (t : Branch) : decode (encode t) = t := by
  simp [decode,encode,unpack_pack,magnitude_natWord]

def Counts (P : Word → Prop) :=
  ∃ (d : ℕ) (a : Word → Bool), Level d a ∧ ∀ w, a w = true ↔ P w

def count (k : Word → ℕ) (h : Small k) : Round :=
  ⟨k,encode,encode,fun t => t.2.1,h,encode_fp,encode_fp,FP.id.snd.fst⟩

theorem embed {A : Type} [Width A] {P : A → Prop} (h : CH P)
    {g : Word → A} (hg : FP g) : Counts (fun w => P (g w)) := by
  classical
  induction h with
  | leaf h => exact ⟨0,_,.base (h.comp hg),fun _ => Iff.rfl⟩
  | not _ ih =>
    obtain ⟨_,a,h,e⟩ := ih hg
    exact ⟨_,_,h.compl,fun w => by simp [← e]⟩
  | and _ _ ih ik =>
    obtain ⟨_,_,h,e⟩ := ih hg
    obtain ⟨_,_,l,u⟩ := ik hg
    exact ⟨_,_,h.inter l,fun w => by simp [e,u]⟩
  | @majority X _ k p hk _ ih =>
    obtain ⟨d,a,h,e⟩ := ih ((hg.comp decode_fp.fst).pair decode_fp.snd)
    have bound := hk.compFP hg
    let c := count _ bound
    refine ⟨d+1,fun w => decide (c.accepts a w),
      .succ c h (fun w => by simp),fun w => ?_⟩
    simp [c,Round.accepts,count,e,decode_encode]

theorem counts_of_CH {P : Word → Prop} (h : CH P) : Counts P := embed h FP.id

end PlanarHgas.BitModel.PP
