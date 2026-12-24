import PlanarHgas.StackFold

/-! Compilation of the binary word combinators. Each program is fixed
before the variable input is supplied. -/
namespace PlanarHgas.Stack
open BitWords Polynomial

variable {A : Type} {u v : A → Word}

theorem Computes.build (h : Computes u v) : Build (fun a => (u a).length) u v := by
  induction h with
  | id => exact .id .id
  | const w => exact .const .id w
  | reindex _ f ih => exact ih.reindex f
  | trans _ _ ih ig => exact ih.trans (ig.param ih.output)
  | pair _ _ ih ig => exact ih.pair ig
  | fst _ ih => exact ih.fst
  | snd _ ih => exact ih.snd
  | append _ _ ih ig => exact ih.append ig
  | reverse _ ih => exact ih.reverse
  | head _ ih => exact ih.head
  | tail _ ih => exact ih.tail
  | isEmpty _ ih => exact ih.isEmpty
  | branch _ _ _ ib it iff => exact ib.branch it iff
  | @foldr A B u v z enc step _ _ _ p hp iv iz is =>
    have hs : Small (fun t : Tail v => (u t.val.1).length)
        (fun t => (enc (acc v step z t)).length) :=
      ⟨p,fun t => hp t.val.1 t.val.2.2 ((List.suffix_cons _ _).trans t.property)⟩
    have hb : Small (fun t : Tail v => (u t.val.1).length)
        (fun t => [t.val.2.1].length) := .const 1
    apply Build.foldr (f := step) iv.binary iz
    exact (is.reindex (fun t : Tail v =>
      (t.val.1,t.val.2.1,acc v step z t))).param (Small.pair .id (hb.pair hs))

theorem Computes.machine (h : Computes u v) :
    ∃ (p : Cmd 1 1) (q : ℕ[X]), ∀ a, p.Runs [u a] [v a] (q.eval (u a).length) :=
  h.build.program

end PlanarHgas.Stack
