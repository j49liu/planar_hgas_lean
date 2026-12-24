import PlanarHgas.StackControl

/-! Peak space of finite-control executions. The bounds count bits on
all active stacks at every machine step. The static register bound is
independent of the inputs. -/
namespace PlanarHgas.Stack
open BitWords Graph Cmd

@[simp] theorem weight_append (x y : List Word) :
    weight (x++y) = weight x + weight y := by simp [weight]

namespace Graph
variable {L : Type} {p : L → Instr L} {a b c : L × List Word} {r s t : ℕ}

theorem step_growth (p : L → Instr L) (a : L × List Word) :
    weight (step p a).2 ≤ weight a.2 + 1 := by
  have ha (op : Op) (x : List Word) : weight (action op x).2 ≤ weight x + 1 := by
    cases op <;> simp only [action] <;> (try split) <;> simp <;> omega
  unfold step
  cases p a.1 with
  | halt => simp
  | act d op next =>
    have hh : weight (a.2.take d) + weight (a.2.drop d) = weight a.2 := by
      rw [← weight_append,List.take_append_drop]
    have he := ha op (a.2.drop d)
    simp only [perform,weight_append]
    omega

theorem iterate_growth (p : L → Instr L) (a : L × List Word) (n : ℕ) :
    weight ((step p)^[n] a).2 ≤ weight a.2 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_growth _ _).trans (by omega)

def Trace (p : L → Instr L) (r s : ℕ) (a b : L × List Word) :=
  ∃ n, Path p r a b n ∧ ∀ i ≤ n, weight ((step p)^[i] a).2 ≤ s

theorem Trace.mono (h : Trace p r s a b) (hs : s ≤ t) : Trace p r t a b := by
  obtain ⟨n,hp,hg⟩ := h
  exact ⟨n,hp,fun i hi => (hg i hi).trans hs⟩

theorem Trace.trans (h : Trace p r s a b) (g : Trace p r s b c) : Trace p r s a c := by
  obtain ⟨n,hp,hg⟩ := h
  obtain ⟨m,hq,hh⟩ := g
  refine ⟨n+m,hp.trans hq,fun k hk => ?_⟩
  rcases le_total k n with he|he
  · exact hg _ he
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [Nat.add_comm,Function.iterate_add_apply,hp.1]
  exact hh _ (by omega)

theorem Path.trace {n : ℕ} (h : Path p r a b n) (hs : weight a.2 + n ≤ s) :
    Trace p r s a b :=
  ⟨n,h,fun i hi => (iterate_growth _ _ _).trans (by omega)⟩

theorem Trace.final (h : Trace p r s a b) (he : p b.1 = .halt) :
    (∃ n, (step p)^[n] a = b) ∧ ∀ k,
      ((step p)^[k] a).2.length ≤ r ∧ weight ((step p)^[k] a).2 ≤ s := by
  obtain ⟨n,hp,hg⟩ := h
  obtain ⟨hu,hv⟩ := hp.final he
  refine ⟨⟨n,hp.1⟩,fun k => ⟨hv _,?_⟩⟩
  rcases le_total k n with h|h
  · exact hg k h
  · rw [hu k h,← hp.1]
    exact hg n le_rfl

end Graph

namespace Cmd
variable {i j k : ℕ} {p : Cmd i j} {q : Cmd j k} {x y z : List Word} {s t : ℕ}

/-- The offset accounts for untouched registers holding data of an
enclosing computation. Linked exits make the bound compositional. -/
def Peak (p : Cmd i j) (x y : List Word) (s : ℕ) :=
  ∀ ⦃L : Type⦄ ⦃g : L → Instr L⦄ ⦃r : ℕ⦄ (d : ℕ) (pre : List Word),
    pre.length = d → d+p.registers ≤ r →
    ∀ {link : Option (p.compile d).Label → L}, Block.Linked (p.compile d) g link →
    Trace g r (weight pre+s) (link (p.compile d).entry,pre++x) (link none,pre++y)

theorem Peak.mono (h : p.Peak x y s) (he : s ≤ t) : p.Peak x y t :=
  fun _ _ _ d pre hd hr _ hb => (h d pre hd hr hb).mono (Nat.add_le_add_left he _)

theorem Runs.peak (h : p.Runs x y t) (hx : x.length = i) :
    p.Peak x y (weight x + t) := by
  obtain ⟨n,hn,h⟩ := h
  intro L g r d pre hd hr link hb
  exact (h.path d pre hd hx hr hb).trace (by simp only [weight_append]; omega)

theorem Peak.seq (h : p.Peak x y s) (k : q.Peak y z s) : (p.seq q).Peak x z s := by
  intro L g r d pre hd hr link hb
  rw [registers] at hr
  exact (h d pre hd (by omega) hb.left).trans (k d pre hd (by omega) hb.right)

theorem Peak.under (h : p.Peak x y s) (w : Word) :
    p.under.Peak (w::x) (w::y) (w.length+s) := by
  intro L g r d pre hd hr link hb
  rw [registers] at hr
  have he := h (r := r) (d+1) (pre++[w]) (by simp [hd]) (by omega) hb
  simpa only [weight_append,weight_cons,weight_nil,Nat.add_zero,Nat.add_assoc,List.append_assoc,
    List.singleton_append] using he

theorem Peak.control (h : p.Peak x y s) :
    Trace (p.compile 0).code p.registers s ((p.compile 0).entry,x) (none,y) := by
  simpa using h 0 [] rfl (by simp : 0+p.registers ≤ p.registers) (p.compile 0).linked

theorem Peak.stop {p : Cmd 1 1} {w : Word} (hw : w.length+2 ≤ s) :
    Peak (loop id (fun _ => p)) [false::w] [w] s := by
  intro L g r d pre hd hr link hb
  have ht : d+1 ≤ r := (Nat.add_le_add_left (registers_le _).1 d).trans hr
  exact (hb.exit (k := some false) hd rfl (by simpa) (by simpa) rfl).trace
    (by simp only [weight_append,weight_cons,weight_nil,List.length_cons]; omega)

theorem Peak.again {p : Cmd 1 1} {w u v : Word} (hw : w.length+2 ≤ s)
    (h : p.Peak [w] [u] s) (k : Peak (loop id (fun _ => p)) [u] [v] s) :
    Peak (loop id (fun _ => p)) [true::w] [v] s := by
  intro L g r d pre hd hr link hb
  have ht : d+1 ≤ r := (Nat.add_le_add_left (registers_le _).1 d).trans hr
  have hk := k d pre hd hr hb
  rw [registers] at hr
  exact ((hb.enter (k := some true) hd (x := [true::w]) (y := [w]) rfl (by simpa)
    (by simpa) rfl).trace (s := weight pre+s)
    (by simp only [weight_append,weight_cons,weight_nil,List.length_cons]; omega)).trans
      ((h d pre hd (by omega) (hb.child (some true))).trans hk)

end Cmd
end PlanarHgas.Stack
