import PlanarHgas.FPRatStep

/-! Correctness invariant for the list compiler. Every prefix, including
one with bad addresses, represents a well-typed rational circuit. -/
namespace PlanarHgas.BitModel
namespace Compiler
open Slp
variable {n : ℕ}

def snapshot (p : Circuit n) : State :=
  (raw p.compile.code,List.ofFn (fun i => wires (p.compile.wires i)))

theorem lookup_snapshot (p : Circuit n) (i : Fin (n+1)) :
    lookup (snapshot p).2 i.val = wires (p.compile.wires i) := by
  simp only [lookup,snapshot,List.length_ofFn,if_pos i.isLt,
    List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

theorem offsets (op : RatOp) (k : ℕ) : offset (k+op.cost) = wires (op.result k) := by
  cases op <;> rfl

theorem snapshot_step (p : Circuit n) (op : RatOp) (i j : Fin (n+1)) :
    pass (snapshot p) (ratOp op,i.val,j.val) = snapshot (p.step op i j) := by
  have hc : (snapshot p).1 ++
      expand ((ratOp op,(snapshot p).1.length),lookup (snapshot p).2 i.val,
        lookup (snapshot p).2 j.val) =
      raw (op.emit p.compile.code (p.compile.wires i) (p.compile.wires j)) := by
    rw [lookup_snapshot,lookup_snapshot,expand_spec]
    simp [snapshot]
  unfold pass
  dsimp only
  rw [hc,raw_length,offsets]
  apply Prod.ext
  · rfl
  · simp only [snapshot,Circuit.compile]
    conv => rhs; rw [List.ofFn_succ']
    simp only [Fin.lastCases_last,Fin.lastCases_castSucc,List.concat_eq_append]
    rfl


def run (l : List RatGate) : State := l.foldl pass (snapshot .one)

theorem run_listing (p : Circuit n) : run (ratListing p) = snapshot p := by
  induction p with
  | one => rfl
  | step p op i j ih =>
    rw [ratListing,run,List.foldl_append,← run,ih]
    exact snapshot_step _ _ _ _

private theorem lookup_exists (p : Circuit n) (k : ℕ) :
    ∃ i : Fin (n+1), lookup (snapshot p).2 k = lookup (snapshot p).2 i.val := by
  by_cases h : k < n+1
  · exact ⟨⟨k,h⟩,rfl⟩
  refine ⟨0,?_⟩
  simp only [lookup,snapshot,List.length_ofFn,if_neg h,Fin.val_zero,if_pos (Nat.succ_pos _)]

theorem run_typed (l : List RatGate) : ∃ p : Circuit l.length, run l = snapshot p := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨.one,rfl⟩
  | append_singleton xs g ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨⟨u,v⟩,a,b⟩ := g
    obtain ⟨i,hi⟩ := lookup_exists p a
    obtain ⟨j,hj⟩ := lookup_exists p b
    obtain ⟨op,ho⟩ : ∃ op, ratOp op = (u,v) := by
      cases u <;> cases v
      · exact ⟨.add,rfl⟩
      · exact ⟨.sub,rfl⟩
      · exact ⟨.mul,rfl⟩
      · exact ⟨.div,rfl⟩
    rw [List.length_append,List.length_singleton]
    refine ⟨.step p op i j,?_⟩
    rw [run,List.foldl_append,← run,hp,← snapshot_step,ho]
    simp only [List.foldl_cons,List.foldl_nil,pass,hi,hj]


theorem snapshot_bits (p : Circuit n) :
    bits (snapshot p) ≤ 4*n*(2*(4*n)+5) + (n+1)*(2*(4*n)+3) := by
  have hs := p.compile_size
  rw [snapshot,bits_pair,List.ofFn_eq_map]
  apply Nat.add_le_add
  · exact (raw_bits _).trans (by gcongr)
  · have h : (List.finRange (n+1)).length = n+1 := by simp
    apply (bits_map_le _ (k := 2*(4*n)+2) ?_).trans
    · rw [h]
    intro i _
    rw [wires,bits_pair]
    have := addr_bound (p.compile.wires i).num
    have := addr_bound (p.compile.wires i).den
    omega

open Polynomial in
theorem run_fp : FP run := by
  refine FP.foldl pass_fp
    (C 4*X*(C 2*(C 4*X)+C 5) + (X+1)*(C 2*(C 4*X)+C 3)) ?_
  intro xs
  obtain ⟨p,hp⟩ := run_typed xs
  change bits (run xs) ≤ _
  rw [hp]
  simp only [eval_mul,eval_add,eval_X,eval_C,eval_one]
  exact (snapshot_bits p).trans (by have := length_le xs; gcongr)

end Compiler
end PlanarHgas.BitModel
