import PlanarHgas.StackPath
import PlanarHgas.StackSimulation

/-! Exact simulation by a finite graph. Static register offsets implement
`under`. The graph has no run-time stack of continuations. -/
namespace PlanarHgas.Stack
open BitWords Graph

namespace Cmd
variable {i j : ℕ} {p : Cmd i j} {x y : List Word} {t : ℕ}
variable {L : Type} {g : L → Instr L} {r : ℕ}

theorem Steps.path (h : p.Steps x y t) :
    ∀ (d : ℕ) (pre : List Word), pre.length = d → x.length = i → d+p.registers ≤ r →
      ∀ {link : Option (p.compile d).Label → L}, Block.Linked (p.compile d) g link →
      Graph.Path g r (link (p.compile d).entry,pre++x) (link none,pre++y) t := by
  induction h <;> intro d pre hd hx hr link hb
  case skip =>
    apply Graph.Path.zero
    simpa [hd,hx,registers] using hr
  case seq h _ ih ig =>
    rw [registers] at hr
    exact (ih d pre hd hx (by omega) hb.left).trans
      (ig d pre hd (h.length hx) (by omega) hb.right)
  case under w _ ih =>
    rw [registers] at hr
    have he := ih (d+1) (pre++[w]) (by simp [hd]) (by simpa using hx) (by omega) hb
    simpa only [List.append_assoc,List.singleton_append] using he
  case new =>
    rw [registers] at hr
    apply hb.single_step hd rfl <;> (try simp only [List.length_cons]) <;> omega
  case free =>
    rw [registers] at hr
    apply hb.single_step hd rfl <;> (try simp only [List.length_cons] at *) <;> omega
  case swap =>
    rw [registers] at hr
    apply hb.single_step hd rfl <;> simp only [List.length_cons] at * <;> omega
  case push =>
    rw [registers] at hr
    apply hb.single_step hd rfl <;> simp only [List.length_cons] at * <;> omega
  case empty =>
    rename_i i j e f x y t h ih
    have hh : d + ([]::x).length ≤ r := by
      rw [hx]
      exact le_trans (Nat.add_le_add_left (registers_le _).1 _) hr
    rw [registers] at hr
    exact (hb.enter (k := none) hd (x := []::x) (y := []::x) rfl hh hh rfl).first
      (ih d pre hd hx (by omega) (hb.child none))
  case bit =>
    rename_i i j e f b w x y t h ih
    have hh : d + ((b::w)::x).length ≤ r := by
      rw [hx]
      exact le_trans (Nat.add_le_add_left (registers_le _).1 _) hr
    rw [registers] at hr
    exact (hb.enter (k := some b) hd (x := (b::w)::x) (y := w::x) rfl hh hh rfl).first
      (ih d pre hd hx (by cases b <;> omega) (hb.child (some b)))
  case done =>
    apply hb.exit (k := none) hd rfl _ _ rfl <;>
      exact (Nat.add_le_add_left (hx.le.trans (registers_le _).1) _).trans hr
  case stop hc =>
    rename_i i c f b w x
    apply hb.exit (k := some b) hd rfl _ _ hc <;>
      exact (Nat.add_le_add_left (hx.le.trans (registers_le _).1) _).trans hr
  case again =>
    rename_i i c f b w x y z t u hc h g' ih ig
    have hh : d + ((b::w)::x).length ≤ r := by
      rw [hx]
      exact le_trans (Nat.add_le_add_left (registers_le _).1 _) hr
    have ht := ig d pre hd (h.length hx) hr hb
    rw [registers] at hr
    exact (hb.enter (k := some b) hd (x := (b::w)::x) (y := w::x) rfl hh hh hc).first
      ((ih d pre hd hx (by cases b <;> omega) (hb.child (some b))).trans ht)

theorem Steps.control (h : p.Steps x y t) (hx : x.length = i) :
    Graph.Path (p.compile 0).code p.registers ((p.compile 0).entry,x) (none,y) t :=
  h.path 0 [] rfl hx (by simp) (p.compile 0).linked

end Cmd

theorem Polytime.graph {f : Word → Word} (h : Polytime f) : Graph.Polytime f := by
  obtain ⟨p,q,hp⟩ := h
  refine ⟨Option (p.compile 0).Label,inferInstance,(p.compile 0).code,
    (p.compile 0).entry,p.registers,q,fun w => ?_⟩
  obtain ⟨t,ht,hs⟩ := hp w
  obtain ⟨he,hb⟩ := (hs.control rfl).final rfl
  exact ⟨none,rfl,he _ ht,hb⟩

theorem Decides.graph {P : Word → Prop} (h : Decides P) : Graph.Decides P := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf.graph,he⟩

theorem ManyOne.graph {P Q : Word → Prop} (h : ManyOne P Q) : Graph.ManyOne P Q := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf.graph,he⟩

end PlanarHgas.Stack
