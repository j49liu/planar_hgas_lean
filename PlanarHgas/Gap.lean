import PlanarHgas.FPConditional

/-! Signed sums over one binary index. The number of terms and each
summand are produced by deterministic polynomial-time programs. -/
namespace PlanarHgas.BitModel
open Finset Polynomial

variable {A B : Type} [Width A] [Width B]

def Gap (f : A → ℤ) : Prop :=
  ∃ (n : A → ℕ) (g : A × ℕ → ℤ), FP n ∧ FP g ∧
    ∀ a, f a = ∑ i ∈ range (n a), g (a,i)

variable {f g : A → ℤ} {u : B → A}

theorem FP.gap (h : FP f) : Gap f :=
  ⟨_,_,.const 1,h.comp FP.id.fst,fun _ => by simp⟩

theorem Gap.comp (hf : Gap f) (hu : FP u) : Gap (fun b => f (u b)) := by
  obtain ⟨n,g,hn,hg,he⟩ := hf
  exact ⟨_,_,hn.comp hu,hg.comp ((hu.comp FP.id.fst).pair FP.id.snd),fun b => he _⟩

theorem Gap.congr (hf : Gap f) (h : ∀ a, f a = g a) : Gap g := funext h ▸ hf

theorem Gap.mulFP (hf : Gap f) (hg : FP g) : Gap (fun a => f a * g a) := by
  obtain ⟨n,w,hn,hw,e⟩ := hf
  exact ⟨_,_,hn,hw.imul (hg.comp FP.id.fst),fun a => by simp only [e,sum_mul]⟩

theorem FP.mulGap (hf : FP f) (hg : Gap g) : Gap (fun a => f a * g a) :=
  (hg.mulFP hf).congr (fun _ => mul_comm _ _)


theorem block_sum {R : Type} [AddCommMonoid R] (n m : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (n*m), f i = ∑ j ∈ range n, ∑ k ∈ range m, f (m*j+k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ,mul_comm n m]

theorem paired_sum {R : Type} [AddCommMonoid R] (n m : ℕ) (f : ℕ → ℕ → R) :
    ∑ i ∈ range (n*m), f (i/m) (i%m) = ∑ j ∈ range n, ∑ k ∈ range m, f j k := by
  rw [block_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j hj => ?_))
  have h := mem_range.mp hj
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt h),Nat.div_eq_of_lt h,add_zero,Nat.mul_add_mod,
    Nat.mod_eq_of_lt h]

theorem Gap.mul (hf : Gap f) (hg : Gap g) : Gap (fun a => f a * g a) := by
  obtain ⟨n,w,hn,hw,e⟩ := hf
  obtain ⟨m,v,hm,hv,k⟩ := hg
  have h := hm.comp (A := A × ℕ) FP.id.fst
  refine ⟨_,_,hn.nmul hm,(hw.comp (FP.id.fst.pair (FP.id.snd.ndiv h))).imul
    (hv.comp (FP.id.fst.pair (FP.id.snd.nmod h))),fun a => ?_⟩
  exact (show f a * g a = _ from by
    rw [e,k,sum_mul]
    simp_rw [mul_sum]).trans (paired_sum (n a) (m a) (fun i j => w (a,i)*v (a,j))).symm


theorem Small.input [HasFuel A] : Small (fun a : A => bits a) :=
  ⟨FP.id.width,X,by simp⟩

theorem bounded_columns [HasFuel A] {n : A → ℕ} {m : A × ℕ → ℕ}
    (hn : FP n) (hm : FP m) : ∃ M : A → ℕ, FP M ∧ ∀ a i, i < n a → m (a,i) ≤ M a := by
  obtain ⟨p,hp⟩ := hm.output
  have hb := ((Small.input.add (hn.size.add (.const 1))).evaluate p).powTwo
  refine ⟨_,hb,fun a i hi => ?_⟩
  have h := (hp (a,i)).trans (poly_mono p (show bits (a,i) ≤ bits a + ((n a).size+1) by
    rw [bits_pair,bits_nat]; exact Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.size_le_size hi.le) _) _))
  rw [bits_nat] at h
  exact (Nat.size_le.mp (Nat.le_of_succ_le h)).le

theorem sum_pad {R : Type} [AddCommMonoid R] {n m : ℕ} (h : n ≤ m) (f : ℕ → R) :
    ∑ i ∈ range n, f i = ∑ i ∈ range m, if i < n then f i else 0 := by
  calc
    _ = ∑ i ∈ range n, if i < n then f i else 0 :=
      sum_congr rfl (fun i hi => (if_pos (mem_range.mp hi)).symm)
    _ = _ := sum_subset (range_mono h) (fun i _ hi => if_neg (mt mem_range.mpr hi))


theorem Gap.sum [HasFuel A] {n : A → ℕ} {f : A × ℕ → ℤ} (hn : FP n) (hf : Gap f) :
    Gap (fun a => ∑ i ∈ range (n a), f (a,i)) := by
  obtain ⟨m,w,hm,hw,e⟩ := hf
  obtain ⟨M,hM,hb⟩ := bounded_columns hn hm
  let v (t : (A × ℕ) × ℕ) := if t.2 < m t.1 then w t else 0
  have hv : FP v := ((FP.id.snd.nlt (hm.comp FP.id.fst)).cond hw (.const 0)).congr (by simp [v])
  have h := hM.comp (A := A × ℕ) FP.id.fst
  refine ⟨_,_,hn.nmul hM,hv.comp
    ((FP.id.fst.pair (FP.id.snd.ndiv h)).pair (FP.id.snd.nmod h)),fun a => ?_⟩
  refine Eq.trans ?_ (paired_sum (n a) (M a) (fun i j => v ((a,i),j))).symm
  refine sum_congr rfl (fun i hi => ?_)
  exact (e _).trans (sum_pad (hb a i (mem_range.mp hi)) (fun j => w ((a,i),j)))

theorem Gap.neg (hf : Gap f) : Gap (fun a => -f a) :=
  (hf.mulFP (.const (-1))).congr (by simp)


theorem Gap.add (hf : Gap f) (hg : Gap g) : Gap (fun a => f a + g a) := by
  obtain ⟨n,w,hn,hw,e⟩ := hf
  obtain ⟨m,v,hm,hv,k⟩ := hg
  have h := hn.comp (A := A × ℕ) FP.id.fst
  refine ⟨_,_,hn.nadd hm,(FP.id.snd.nlt h).cond hw
    (hv.comp (FP.id.fst.pair (FP.id.snd.nsub h))),fun a => ?_⟩
  simp only [e,k,sum_range_add,decide_eq_true_eq]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
  · exact sum_congr rfl fun i _ => by simp

end PlanarHgas.BitModel
