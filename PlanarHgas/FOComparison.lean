import PlanarHgas.FOBlocks

/-! Comparison of two uniformly presented sums. A correction by a
multiple of the radix keeps every remainder calculation nonnegative. -/

namespace PlanarHgas.Circuits.FO

open BitWords FixedField Arithmetic

variable {A : Type} {Γ : Context A} {B T i x y u v : A → ℕ} {f : A → ℤ}

private theorem local_eq (B T x y u v : ℕ) (hb : 0 < B) :
    localValue B T ((x : ℤ)-y) ((u : ℤ)-v) =
      ((x + B * ((u+T+v*(B-1))%B) : ℕ) : ℤ) - ((y + B*T : ℕ) : ℤ) := by
  have h : ((u+T+v*(B-1) : ℕ) : ℤ) = ((u : ℤ)-v+T) + B*v := by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hb,Nat.cast_one]
    ring
  rw [Nat.cast_add,Nat.cast_mul,Int.natCast_emod,h,Int.add_mul_emod_self_left,localValue]
  push_cast
  ring

private def Diff (Γ : Context A) (f : A → ℤ) : Prop :=
  ∃ x y, Value majority Γ x ∧ Value majority Γ y ∧ ∀ a, f a = (x a : ℤ) - y a

private theorem local_def (hb : Value majority Γ B) (ht : Value majority Γ T)
    (hx : Value majority Γ x) (hy : Value majority Γ y) (hu : Value majority Γ u)
    (hv : Value majority Γ v) (hpos : ∀ a, 0 < B a) :
    Diff Γ (fun a => localValue (B a) (T a) ((x a : ℤ)-y a) ((u a : ℤ)-v a)) :=
  ⟨_,_,hx.add (hb.mul (((hu.add ht).add (hv.mul (hb.sub (.const 1)))).mod hb)),
    hy.add (hb.mul ht),fun a => local_eq _ _ _ _ _ _ (hpos a)⟩

private theorem Diff.wins_def (hf : Diff Γ f) (ht : Value majority Γ T)
    (hi : Value majority Γ i) : Bare majority Γ (fun a => wins (T a) (i a) (f a)) := by
  obtain ⟨x,y,hx,hy,h⟩ := hf
  apply ((hi.eq (.const 0)).ite (hy.lt hx) ((ht.add hy).lt hx)).congr
  intro a
  rw [wins,h]
  split <;> omega

private theorem Diff.close_def (hf : Diff Γ f) (ht : Value majority Γ T) :
    Bare majority Γ (fun a => |f a| ≤ (T a : ℤ)) := by
  obtain ⟨x,y,hx,hy,h⟩ := hf
  apply ((hy.le (ht.add hx)).and (hx.le (ht.add hy))).congr
  intro a
  rw [h,abs_le]
  omega

theorem compare_totals (p q : Powers) :
    Bare majority root (fun w => p.total w > q.total w) := by
  let n := fun w => p.count w + q.count w
  let k := fun w => widthFor (n w)
  let t := fun w => 2*n w
  let b := fun w => 2^k w
  let g (a : Word × ℕ) := (p.chunk a.1 (k a.1) a.2 : ℤ) - q.chunk a.1 (k a.1) a.2
  let z (a : Word × ℕ) := localValue (b a.1) (t a.1) (g a) (g (a.1,a.2+1))
  have hn : Value majority root n := p.num.add q.num
  have hk : Value majority root k := hn.size.add (.const 2)
  have ht : Value majority root t := (Value.const 2).mul hn
  have hb : Value majority root b := radix_def hn
  have hp := p.chunk_def hk hb
  have hq := q.chunk_def hk hb
  have hz : Diff root.up z :=
    local_def hb.fst ht.fst hp hq (hp.slide.atArg (Value.snd.add (.const 1)))
      (hq.slide.atArg (Value.snd.add (.const 1))) (fun _ => Nat.pow_pos (by decide))
  have hl := p.top.add q.top
  have hw := hz.wins_def ht.fst .snd
  have hc := hz.close_def ht.fst
  simp only [power_test]
  apply hl.ex
  apply hw.and
  apply hl.fst.all
  exact (Value.snd.fst.lt .snd).imp hc.slide

theorem Presented.positive {f : Word → ℝ} (hf : Presented f) :
    Bare majority root (fun w => 0 < f w) := by
  obtain ⟨p,q,h⟩ := hf
  apply (compare_totals p q).congr
  intro w
  rw [h,sub_pos]
  exact_mod_cast Iff.rfl

end PlanarHgas.Circuits.FO
