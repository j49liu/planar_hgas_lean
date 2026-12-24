import PlanarHgas.QEPiece

/-! Closure of piecewise rational parameter functions under arithmetic,
total division and tests of their signs. -/
namespace PlanarHgas.QE
open Sturm
noncomputable section
variable {A : Type} {R : Subring (A → ℝ)}

def Regular (R : Subring (A → ℝ)) (f : A → ℝ) :=
  Piece R (fun g => ∃ p q : R, g = fun a => p.val a / q.val a) f

variable {f g : A → ℝ}

theorem Regular.frac (p q : R) : Regular R (fun a => p.val a / q.val a) :=
  .leaf ⟨p,q,rfl⟩

theorem Regular.of_mem (h : f ∈ R) : Regular R f := by
  simpa using (Regular.frac (⟨f,h⟩ : R) 1)

theorem Regular.zero (R : Subring (A → ℝ)) : Regular R (fun _ => 0) :=
  .of_mem R.zero_mem

theorem Regular.one (R : Subring (A → ℝ)) : Regular R (fun _ => 1) :=
  .of_mem R.one_mem

theorem Regular.natCast (R : Subring (A → ℝ)) (n : ℕ) : Regular R (fun _ => (n:ℝ)) :=
  .of_mem (n : R).property

theorem Regular.congr (hf : Regular R f) {f' : A → ℝ} (he : ∀ a, f a = f' a) :
    Regular R f' := funext he ▸ hf

theorem Regular.inv (hf : Regular R f) : Regular R (fun a => (f a)⁻¹) := by
  apply Piece.extend hf (fun _ x => x⁻¹)
  rintro _ ⟨p,q,rfl⟩
  exact (Regular.frac q p).congr (fun a => (inv_div ..).symm)

theorem Regular.neg (hf : Regular R f) : Regular R (fun a => -f a) := by
  apply Piece.extend hf (fun _ x => -x)
  rintro _ ⟨p,q,rfl⟩
  exact (Regular.frac (-p) q).congr (fun _ => neg_div ..)

theorem Regular.mul (hf : Regular R f) (hg : Regular R g) : Regular R (fun a => f a * g a) := by
  apply Piece.extend hf (fun a x => x * g a)
  rintro _ ⟨p,q,rfl⟩
  apply Piece.extend hg (fun a y => p.val a / q.val a * y)
  rintro _ ⟨r,s,rfl⟩
  exact (Regular.frac (p*r) (q*s)).congr (fun _ => (div_mul_div_comm ..).symm)

theorem Regular.div (hf : Regular R f) (hg : Regular R g) : Regular R (fun a => f a / g a) :=
  (hf.mul hg.inv).congr (fun _ => (div_eq_mul_inv ..).symm)

theorem zero_iff (x : ℝ) : x = 0 ↔ sgn x = 0 := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [h.ne,sgn_neg h]
  · simp [h]
  · simp [h.ne',sgn_pos h]

theorem Regular.sign (hf : Regular R f) : Disc R (fun a => sgn (f a)) := by
  apply Piece.extend hf (fun _ x => sgn x)
  rintro _ ⟨p,q,rfl⟩
  apply ((Disc.sign p).zip (Disc.sign q) (· * ·)).congr
  intro a
  dsimp only
  rw [div_eq_mul_inv,sgn_mul]
  rcases lt_trichotomy (q.val a) 0 with h|h|h
  · rw [sgn_neg h,sgn_neg (inv_neg''.mpr h)]
  · simp [h]
  · rw [sgn_pos h,sgn_pos (inv_pos.mpr h)]

theorem Regular.eqZero (hf : Regular R f) : Disc R (fun a => f a = 0) :=
  (hf.sign.map (· = 0)).congr (fun _ => propext (zero_iff _).symm)

theorem Regular.ite {p : A → Prop} [DecidablePred p]
    (hp : Disc R p) (hf : Regular R f) (hg : Regular R g) :
    Regular R (fun a => if p a then f a else g a) := by
  classical
  refine (hp.bindPiece (Q := fun u => ∃ v w : R, u = fun a => v.val a / w.val a)
    (fun z a => if z then f a else g a) ?_).congr (by intro a; split <;> simp_all)
  intro z
  by_cases hz : z
  · simpa only [if_pos hz] using (show Regular R f from hf)
  · simpa only [if_neg hz] using (show Regular R g from hg)

theorem Regular.add (hf : Regular R f) (hg : Regular R g) : Regular R (fun a => f a + g a) := by
  apply Piece.extend hf (fun a x => x + g a)
  rintro _ ⟨p,q,rfl⟩
  apply Piece.extend hg (fun a y => p.val a / q.val a + y)
  rintro _ ⟨r,s,rfl⟩
  have hq := (Regular.of_mem q.property).eqZero
  have hs := (Regular.of_mem s.property).eqZero
  apply (Regular.ite hq (Regular.frac r s)
    (Regular.ite hs (Regular.frac p q) (Regular.frac (p*s + q*r) (q*s)))).congr
  intro a
  by_cases h : q.val a = 0
  · simp [h]
  by_cases k : s.val a = 0
  · simp [h,k]
  simp only [if_neg h,if_neg k]
  exact (div_add_div (p.val a) (r.val a) h k).symm

theorem Regular.sub (hf : Regular R f) (hg : Regular R g) : Regular R (fun a => f a - g a) :=
  (hf.add hg.neg).congr (fun _ => (sub_eq_add_neg ..).symm)

end
end PlanarHgas.QE
