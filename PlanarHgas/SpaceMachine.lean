import PlanarHgas.SpaceCounting
import PlanarHgas.PPMachine

/-! The separate machine hierarchy admits the same space simulation.
Its subroutines are arbitrary polynomial-time stack programs.
The unary clock is evaluated once before counting begins. -/
namespace PlanarHgas.BitModel.PP
open BitWords Width Stack Polynomial

private theorem poly_space {f : Word → Word} (h : Polytime f) :
    SpaceBuild List.length id f := (Build.space ⟨.id,h⟩)

private theorem feed {A : Type} {n : A → ℕ} {u v : A → Word} {f : Word → Word}
    (h : SpaceBuild n u v) (hf : SpaceBuild List.length id f) :
    SpaceBuild n u (fun a => f (v a)) :=
  h.trans ((hf.reindex v).param h.output)

private theorem run_answer (p : MachineRound) {a : Word → Bool}
    (ha : SpaceBuild List.length id (fun w => [a w])) :
    SpaceBuild List.length id
      (fun u => [p.finish (a (p.first u) :: a (p.second u) :: u)]) := by
  have h₁ := feed (poly_space p.first_time) ha
  have h₂ := feed (poly_space p.second_time) ha
  have hi : Build List.length id id := .id .id
  exact feed (h₁.append (h₂.append hi.space)) (poly_space p.finish_time)

abbrev WithClock := Word × Word

private def answer (p : MachineRound) (a : Word → Bool) (x : WithClock × ℕ) :=
  let u := encode (x.1.1,x.2)
  p.finish (a (p.first u) :: a (p.second u) :: u)

private theorem answer_space (p : MachineRound) {a : Word → Bool}
    (ha : SpaceBuild List.length id (fun w => [a w])) : FS (answer p a) := by
  have hf : FP (fun t : WithClock × ℕ => encode (t.1.1,t.2)) :=
    encode_fp.comp (FP.id.fst.fst.pair FP.id.snd)
  have hb : Build bits Width.code (fun t : WithClock × ℕ => encode (t.1.1,t.2)) :=
    (hf.build.congr (fun t => code_binary _)).unbinary
  exact feed hb.space (run_answer p ha)

private theorem clock_count : Small (fun t : WithClock => t.2.length) :=
  ⟨FP.id.snd.length,X,fun t => by
    rw [eval_X]
    exact (length_le t.2).trans (Nat.le_add_left _ (bits t.1))⟩

private def start (p : MachineRound) (x : Word) := (x,List.replicate (p.coins x) false)

private theorem start_space (p : MachineRound) :
    SpaceBuild List.length id (fun w => Width.code (start p w)) ∧
      Stack.Small List.length (fun w => bits (start p w)) := by
  have ht : Build List.length id (fun w : Word => List.replicate (p.coins w) false) :=
    ⟨.id,p.clock⟩
  have hw : Build List.length id Width.code := FP.id.raw
  refine ⟨(hw.pair (ht.binary.congr (fun w => (code_binary _).symm))).space,?_⟩
  simp only [start,bits_pair,bits_word]
  exact ((Stack.Small.const 2).mul .id).add
    ((Stack.Small.const 2).mul ht.output)

theorem MachineLevel.space {d : ℕ} {f : Word → Bool} (h : MachineLevel d f) :
    SpaceBuild List.length id (fun w => [f w]) := by
  induction h with
  | base h => exact poly_space h
  | @succ d a f p _ e ih =>
    have hv := CountingSpace.count (answer_space p ih) clock_count
    obtain ⟨hx,hs⟩ := start_space p
    apply (hx.trans ((SpaceBuild.reindex hv (start p)).param hs)).congr
    intro x
    apply congrArg (fun b => [b])
    apply Bool.eq_iff_iff.mpr
    rw [e,decide_eq_true_eq]
    simp only [start,List.length_replicate,MachineRound.accepts,answer]

theorem Hierarchy.pspace {P : Word → Prop} (h : Hierarchy P) : Graph.PSPACE P := by
  obtain ⟨_,_,hv,he⟩ := h
  exact Graph.pspace_of_space hv.space he

end PlanarHgas.BitModel.PP
