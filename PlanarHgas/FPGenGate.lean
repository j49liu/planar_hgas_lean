import PlanarHgas.FPGenPass

/-! Appending one rational gate and the simulation relation for the
typed emitter. The tape copy stores both source addresses. -/

namespace PlanarHgas.BitModel.Builder

open Slp Polynomial
variable {A B D E : Type} [Width A] [Width B] [Width D] [Width E]
  [Frame A] [Frame B] [Frame D] [Frame E]

theorem Build.seq {f : A → Gen B} {g : A → B → Gen D} (hf : Build f)
    (hg : Build (fun x : A × B => g x.1 x.2)) :
    Build (fun a => f a >>= fun b => g a b) := hf.bind hg

theorem Safe.rev {f : A → List B} (h : Safe f) : Safe (fun a => (f a).reverse) :=
  ⟨h.fp.reverse,fun hx => ⟨by rw [List.length_reverse]; exact (h.val hx).1,
    fun _ ha => (h.val hx).2 _ (List.mem_reverse.mp ha)⟩⟩

theorem Safe.mapWith {v : A → List B} {f : A → B → D} (hv : Safe v)
    (hf : Safe (fun t : A × B => f t.1 t.2)) :
    Safe (fun x => (v x).map (f x)) := by
  refine ⟨hv.fp.mapWith hf.fp,?_⟩
  intro l w x hx
  refine ⟨by rw [List.length_map]; exact (hv.val hx).1,?_⟩
  intro _ hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact hf.val (x := (x,a)) ⟨hx,(hv.val hx).2 _ ha⟩

def clip (n i : ℕ) := if i ≤ n then i else 0

def emit (op : RatOp) (i j : ℕ) : Gen ℕ := fun s =>
  (s.length+1,s ++ [(ratOp op,clip s.length i,clip s.length j)])

omit [Frame A] in
private theorem clip_fp {i j : A → ℕ} (hi : FP i) (hj : FP j) :
    FP (fun x => clip (i x) (j x)) := by
  apply ((hj.nle hi).cond hj (.const 0)).congr
  simp [clip]

theorem emit_build (op : RatOp) {i j : A → ℕ} (hi : Safe i) (hj : Safe j) :
    Build (fun x => emit op (i x) (j x)) := by
  have hl : FP (fun t : A × Tape => t.2.length) := FP.id.snd.length
  have hg := (FP.const (ratOp op)).pair
    ((clip_fp hl (hi.fp.comp FP.id.fst)).pair (clip_fp hl (hj.fp.comp FP.id.fst)))
  refine ⟨(hl.nadd (.const 1)).pair (FP.id.snd.append (hg.cons (.const []))),1,?_⟩
  intro l w x s hx hs
  change Tracks l w s (s.length+1,s++[(ratOp op,clip s.length (i x),clip s.length (j x))]) _
  rw [eval_one]
  refine ⟨by simp,by simp,?_,?_⟩
  · intro g h
    simp only [List.mem_append,List.mem_singleton] at h
    simp only [List.length_append,List.length_cons,List.length_nil]
    rcases h with h|rfl
    · exact Frame.mono (hs g h) (by omega)
    have hb (k) : (clip s.length k).size ≤ w+(s.length+1) :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by unfold clip; split <;> omega)
    exact ⟨⟨trivial,trivial⟩,hb _,hb _⟩
  · change (s.length+1).size ≤ _
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_add_left _ _)

section
variable {X Y U V : Type}
def tape (s : Emit.Bank) := ratListing s.code

def Sends (f : Emit.Gen X) (g : Gen Y) (R : X → Y → Prop) :=
  ∀ s, R (f s).1 (g (tape s)).1 ∧ tape (f s).2 = (g (tape s)).2

variable {f : Emit.Gen X} {g : Gen Y} {R : X → Y → Prop} {T : U → V → Prop}

theorem Sends.pure {x : X} {y : Y} (h : R x y) :
    Sends (pure x) (pure y) R := fun _ => ⟨h,rfl⟩

theorem Sends.bind {c : X → Emit.Gen U} {d : Y → Gen V} (h : Sends f g R)
    (k : ∀ x y, R x y → Sends (c x) (d y) T) :
    Sends (f >>= c) (g >>= d) T := by
  intro s
  obtain ⟨hr,he⟩ := h s
  have ht := k _ _ hr (f s).2
  rw [he] at ht
  exact ht

theorem Sends.weaken {P : X → Y → Prop} (h : Sends f g R)
    (e : ∀ x y, R x y → P x y) : Sends f g P :=
  fun s => ⟨e _ _ (h s).1,(h s).2⟩

theorem send_emit (op : RatOp) (i j : ℕ) :
    Sends (Emit.gate op i j) (emit op i j) Eq := by
  intro s
  have he (k) : (Emit.wire s k).val = clip s.size k := by
    unfold Emit.wire clip
    split <;> split <;> first | rfl | omega
  simp only [Emit.gate,emit,tape,ratListing,ratListing_length,he,and_self]

def nilWire : Gen ℕ := emit .sub 0 0
theorem send_zero : Sends Emit.zero nilWire Eq := send_emit _ _ _

end

theorem nil_build : Build (fun _ : A => nilWire) := emit_build _ .zero .zero

end PlanarHgas.BitModel.Builder
