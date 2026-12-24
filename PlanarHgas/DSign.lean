import PlanarHgas.DScore
import PlanarHgas.DOracle

/-! Section 6.9. Locate the first reliable sign bit with a third
counting level. Subsequent deterministic postprocessing and the
reductions into PosSLP do not change that level. -/
namespace PlanarHgas.CHR
open BitModel BitWords Slp.Emit

noncomputable def index (N : ℕ) (x : ℤ) :=
  leastIndex (2*N+1) (fun i => away N (scaled x i))

theorem first_index (N : ℕ) (x : ℤ) :
    firstTest N x ↔ index N x ≤ 2*N ∧ score N (scaled x (index N x)) < 16*N := by
  let P (i : ℕ) := away N (scaled x i)
  have reliable (h : index N x ≤ 2*N) : P (index N x) :=
    (least_spec (2*N+1) P).resolve_left (Nat.ne_of_lt (Nat.lt_succ_iff.mpr h))
  constructor
  · rintro ⟨j,hj,ha,hb,hc⟩
    have hi : index N x ≤ j := least_le_of (p := P) ha
    have hk : index N x = j := le_antisymm hi
      (le_of_not_gt fun h => hc _ h (reliable (hi.trans hj)))
    rw [hk]
    exact ⟨hj,hb⟩
  · rintro ⟨hi,h⟩
    exact ⟨_,hi,reliable hi,h,fun j hj => (lt_least.mp hj).2 j le_rfl⟩

theorem index_three : DTime 3 (fun w => index (scaleLimit w) (outputOf w)) := by
  have hv := score_two.pair (.fp (scaleLimit_fp.comp FP.id.fst))
  have h := hv.map ((((FP.const 2).nmul FP.id.snd).nle FP.id.fst).and
    (FP.id.fst.nle ((FP.const 30).nmul FP.id.snd)))
  apply DTime.first (((FP.const 2).nmul scaleLimit_fp).nadd (.const 1)) h
  simp [away]

theorem sign_three :
    ∃ f : Word → Bool, DTime 3 f ∧ ∀ w, f w = true ↔ posSLP w := by
  have h := score_two.promote.comp ((DTime.fp FP.id).pair index_three)
  have s := (index_three.pair h).pair (.fp scaleLimit_fp)
  have r := s.map ((FP.id.fst.fst.nle ((FP.const 2).nmul FP.id.snd)).and
    (FP.id.fst.snd.nlt ((FP.const 16).nmul FP.id.snd)))
  exact ⟨_,r,fun w => by simp [valid_sign,first_index]⟩

end PlanarHgas.CHR
