import PlanarHgas.BitPrograms

/-! Bounded list recursion. The bound on accumulator width must hold
at every suffix of the actual input, even if a later step discards it. -/
namespace PlanarHgas.BitModel
open Polynomial List
variable {A B D : Type} [Width A] [Width B] [Width D]

theorem bits_suffix {s l : List A} (h : s <:+ l) : bits s ≤ bits l := by
  obtain ⟨t,rfl⟩ := h
  rw [bits_append]
  exact Nat.le_add_left ..

omit [Width A] [Width B] [Width D] in
theorem fold_cost_bound (f : A × B × D → D) (t : A × B × D → ℕ)
    (x : A) (z : D) (l : List B) (c : ℕ)
    (h : ∀ b s, b::s <:+ l → t (x,b,fold f x z s) ≤ c) :
    foldCost f t x z l ≤ 1 + l.length * (c+1) := by
  induction l with
  | nil => simp [foldCost]
  | cons b l ih =>
    have h₁ := ih (fun a s ha => h a s (ha.trans (suffix_cons b l)))
    have h₂ := h b l suffix_rfl
    rw [foldCost,length_cons,Nat.succ_mul]
    omega

theorem FP.reduce {v : A → List B} {z : A → D} {f : A × B × D → D}
    (hv : FP v) (hz : FP z) (hf : FP f) (r : ℕ[X])
    (hr : ∀ a s, s <:+ v a → bits (fold f a (z a) s) ≤ r.eval (bits a)) :
    FP (fun a => fold f a (z a) (v a)) := by
  obtain ⟨s,l,hs,hl⟩ := hv
  obtain ⟨t,p,ht,hp⟩ := hz
  obtain ⟨u,q,hu,hq⟩ := hf
  let C₀ := q.comp (X+l+r)
  refine ⟨_, l+p+(1+l*(C₀+1))+1+r, .reduce hs ht hu, fun a => ?_⟩
  have hu' (b : B) (ys : List B) (h : b::ys <:+ v a) :
      u (a,b,fold f a (z a) ys) ≤ C₀.eval (bits a) := by
    have hb := (bits_mem (h.subset List.mem_cons_self)).trans (hl a).2
    have hy := hr a ys ((suffix_cons b ys).trans h)
    unfold C₀
    rw [eval_comp,eval_add,eval_add,eval_X]
    refine (hq _).1.trans (poly_mono q ?_)
    rw [bits_pair,bits_pair]
    omega
  have hh := fold_cost_bound f u a (z a) (v a) _ hu'
  have hlen := Nat.mul_le_mul_right (C₀.eval (bits a) + 1)
    ((length_le (v a)).trans (hl a).2)
  have h₁ := (hl a).1
  have h₂ := (hp a).1
  have h₃ := hr a (v a) suffix_rfl
  simp only [eval_add,eval_one,eval_mul]
  omega

theorem FP.foldr {z : D} {f : A → D → D} (hf : FP (fun p : A × D => f p.1 p.2))
    (p : ℕ[X]) (h : ∀ xs : List A, bits (xs.foldr f z) ≤ p.eval (bits xs)) :
    FP (fun xs : List A => xs.foldr f z) := by
  exact FP.reduce (f := fun u : List A × A × D => f u.2.1 u.2.2)
    FP.id (FP.const z) (hf.comp FP.id.snd) p
    (fun xs ys hys => (h ys).trans (poly_mono _ (bits_suffix hys)))

theorem FP.append {f g : A → List B} (hf : FP f) (hg : FP g) : FP (fun x => f x ++ g x) :=
  (FP.basic .append X (fun ⟨_,_⟩ => by simp)).comp (hf.pair hg)


theorem FP.output {f : A → B} (hf : FP f) :
    ∃ p : ℕ[X], ∀ x, bits (f x) ≤ p.eval (bits x) := by
  obtain ⟨_,p,_,h⟩ := hf
  exact ⟨p,fun x => (h x).2⟩

omit [Width A] in
theorem bits_map_le {f : A → B} (xs : List A) {k : ℕ} (h : ∀ a ∈ xs, bits (f a) ≤ k) :
    bits (xs.map f) ≤ xs.length * (k+1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := ih (fun y hy => h y (mem_cons_of_mem _ hy))
    have h₂ := h x mem_cons_self
    rw [map_cons,bits_cons,length_cons,Nat.succ_mul]
    omega

theorem FP.map {f : A → B} (hf : FP f) : FP (fun xs : List A => xs.map f) := by
  obtain ⟨p,hp⟩ := hf.output
  let step := fun a ys => f a :: ys
  have he (xs : List A) : xs.foldr step [] = xs.map f := by
    induction xs <;> simp_all only [foldr_cons,foldr_nil,map_cons,map_nil,step]
  refine (FP.foldr (z := []) (f := step)
    ((hf.comp FP.id.fst).cons FP.id.snd) (X*(p+1)) ?_).congr he
  intro xs
  rw [he,eval_mul,eval_add,eval_X,eval_one]
  exact (bits_map_le xs (k := p.eval (bits xs))
    (fun a ha => (hp a).trans (poly_mono _ (bits_mem ha)))).trans
    (Nat.mul_le_mul_right _ (length_le xs))

theorem FP.bind {f : A → Option B} {g : B → Option D} (hf : FP f) (hg : FP g) :
    FP (fun x => (f x).bind g) := by
  apply (hf.option (FP.const none) (hg.comp FP.id.snd)).congr
  intro x
  cases f x <;> rfl

theorem FP.mapOption {f : A → Option B} {g : B → D} (hf : FP f) (hg : FP g) :
    FP (fun x => (f x).map g) := by
  apply (hf.bind hg.some).congr
  intro x
  cases f x <;> rfl

theorem FP.zipOption {f : A → Option B} {g : A → Option D} (hf : FP f) (hg : FP g) :
    FP (fun x => (f x).bind (fun y => (g x).map (fun z => (y,z)))) := by
  have h : FP (fun x : A × B => (g x.1).elim (none : Option (B × D))
      (fun z => Option.some (x.2,z))) :=
    (hg.comp FP.id.fst).option (.const _) ((FP.id.fst.snd.pair FP.id.snd).some)
  apply (hf.option (.const none) h).congr
  intro x
  cases f x with
  | none => rfl
  | some y =>
    rw [Option.elim_some]
    change (g x).elim none (fun z => Option.some (y,z)) = (g x).map (fun z => (y,z))
    cases g x <;> rfl

private def collect (x : Option A) (xs : Option (List A)) :=
  x.bind fun a => xs.map (fun l => a::l)

private theorem collect_fp : FP (fun p : Option A × Option (List A) => collect p.1 p.2) := by
  apply ((FP.id.fst.zipOption FP.id.snd).mapOption (FP.id.fst.cons FP.id.snd)).congr
  rintro ⟨x,l⟩
  cases x <;> cases l <;> rfl

private theorem collect_size (xs : List (Option A)) :
    bits (xs.foldr collect (some [])) ≤ bits xs + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [foldr_cons,bits_cons]
    generalize xs.foldr collect (some []) = z at *
    cases x <;> cases z <;> simp [collect] at *; omega


theorem FP.mapM {f : A → Option B} (hf : FP f) :
    FP (fun xs : List A => xs.mapM f) := by
  have h : FP (fun l : List (Option B) => l.foldr collect (Option.some [])) :=
    FP.foldr collect_fp (X+1) (fun l => by simpa using collect_size l)
  apply (h.comp hf.map).congr
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,foldr_cons,List.mapM_cons,ih]
    cases f x <;> cases xs.mapM f <;> rfl

end PlanarHgas.BitModel
