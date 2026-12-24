import PlanarHgas.FPIterate
import Mathlib.Data.Nat.Log

/-! Polynomial-cost natural-valued functions whose numerical values are
polynomially bounded. They can be used as loop counts. -/
namespace PlanarHgas.BitModel
open Polynomial BitWords

variable {A : Type} [Width A] {f g : A → ℕ}

structure Small (f : A → ℕ) : Prop where
  fp : FP f
  bound : ∃ p : ℕ[X], ∀ a, f a ≤ p.eval (bits a)

theorem Small.const (n : ℕ) : Small (fun _ : A => n) :=
  ⟨.const n,C n,by simp⟩

theorem Small.add (hf : Small f) (hg : Small g) : Small (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := hf.bound
  obtain ⟨q,hq⟩ := hg.bound
  exact ⟨hf.fp.nadd hg.fp,p+q,fun x => by rw [eval_add]; exact Nat.add_le_add (hp x) (hq x)⟩

theorem Small.sub (hf : Small f) (hg : Small g) : Small (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := hf.bound
  exact ⟨hf.fp.nsub hg.fp,p,fun x => (Nat.sub_le _ _).trans (hp x)⟩

theorem Small.mul (hf : Small f) (hg : Small g) : Small (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf.bound
  obtain ⟨q,hq⟩ := hg.bound
  exact ⟨hf.fp.nmul hg.fp,p*q,fun x => by rw [eval_mul]; exact Nat.mul_le_mul (hp x) (hq x)⟩


theorem clog_size (n : ℕ) : Nat.clog 2 n = (n-1).size := by
  apply Nat.le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have := Nat.size_le.mp (le_refl (n-1).size)
    omega
  · rw [Nat.size_le]
    have h := Nat.le_pow_clog (by decide : 1 < 2) n
    have hh : 0 < 2^Nat.clog 2 n := by positivity
    omega

theorem FP.size (hf : FP f) : Small (fun a => (f a).size) := by
  obtain ⟨p,hp⟩ := hf.output
  refine ⟨(hf.width.nsub (.const 1)).congr ?_,p,fun x => ?_⟩
  · simp [bits_nat]
  · exact (Nat.le_add_right _ 1).trans (hp x)

theorem FP.clog (hf : FP f) : Small (fun a => Nat.clog 2 (f a)) := by
  simp only [clog_size]
  exact (hf.nsub (.const 1)).size

theorem Small.clog (hf : Small f) : Small (fun a => Nat.clog 2 (f a)) := hf.fp.clog

theorem Small.unary [HasFuel A] (hf : Small f) :
    FP (fun a => List.replicate (f a) ()) := by
  obtain ⟨p,hp⟩ := hf.bound
  exact hf.fp.unary p hp

theorem Small.powTwo [HasFuel A] (hf : Small f) : FP (fun a => 2 ^ f a) := by
  obtain ⟨p,hp⟩ := hf.bound
  apply (FP.magnitude.comp ((hf.fp.replicate (.const false) p hp).append (.const [true]))).congr
  intro a
  generalize f a = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,pow_succ]
    exact (congrArg (2 * ·) ih).trans (Nat.mul_comm _ _)

end PlanarHgas.BitModel
