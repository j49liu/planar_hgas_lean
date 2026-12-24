import PlanarHgas.DenseHermiteHeight
import PlanarHgas.EmitBits

/-! Output size for the executable reduction of an integral sign test to PosSLP.
The bounds count gates and the bits of their serialized program. -/

namespace PlanarHgas.Slp.Emit

open DenseRat BitWords

/-- The denominator comes first, as in `denseQuery`. Hermite reduction
handles repeated poles before compiling the two possible orientations. -/
def hermiteQuery (d a : List ℤ) (σ : ℤ) : Σ m, Program m :=
  let r := hermite a d
  denseQuery r.2 r.1 σ

def hermiteGateBound (L : ℕ) := queryCost L (hermiteBits L L) (hermiteBits L L)

def hermiteWordBound (L : ℕ) :=
  let N := hermiteGateBound L
  2 * (N * (4 * N + 8)) + 15 * N

theorem hermiteWordBound_mono {L L' : ℕ} (h : L ≤ L') :
    hermiteWordBound L ≤ hermiteWordBound L' := by
  have hg : hermiteGateBound L ≤ hermiteGateBound L' :=
    queryCost_mono h (hermiteBits_mono h h) (hermiteBits_mono h h)
  unfold hermiteWordBound
  dsimp only
  gcongr

theorem hermiteQuery_spec {d a : List ℤ} {σ : ℤ} (hv : (input d a).valid)
    (hσ : σ = 1 ∨ σ = -1) :
    let p := hermiteQuery d a σ
    p.1 ≤ hermiteGateBound (listBits d + listBits a) ∧
      (0 < (σ : ℝ) * (input d a).value ↔ p.2.positive) := by
  let L := listBits d + listBits a
  let r := hermite a d
  obtain ⟨hr, he, hs, hn⟩ := hermite_spec a d hv
  have hv' : (input r.2 r.1).valid := hr
  have he' : (input r.2 r.1).value = (input d a).value := he
  obtain ⟨hg, hp⟩ := denseQuery_spec hv' hs hσ
  rw [he'] at hp
  refine ⟨hg.trans ?_, hp⟩
  have hd : (intPoly d).natDegree ≤ L := by
    rw [← degree_eq]
    exact (degree_le_length d).trans ((listBits_bounds d).1.trans (Nat.le_add_right _ _))
  have ha : bits a ≤ L := (listBits_bounds a).2.trans (Nat.le_add_left _ _)
  have hb : bits d ≤ L := (listBits_bounds d).2.trans (Nat.le_add_right _ _)
  obtain ⟨ca, cd⟩ := hermite_bits (a := a) (d := d) (τ := L) hv
    (fun i => (bits_bound a i).trans (pow_le_pow_right₀ (by decide) ha))
    (fun i => (bits_bound d i).trans (pow_le_pow_right₀ (by decide) hb))
  have hm := hermiteBits_mono hd (le_refl L)
  rw [degree_eq]
  exact queryCost_mono (hn.trans hd) (cd.trans hm) (ca.trans hm)

/-- The exact emitted bit string has a polynomial bound in the two input
list sizes. The original integral may have poles of arbitrary multiplicity. -/
theorem hermite_posSLP {d a : List ℤ} {σ : ℤ} (hv : (input d a).valid)
    (hσ : σ = 1 ∨ σ = -1) :
    let w := programBits (hermiteQuery d a σ).2
    w.length ≤ hermiteWordBound (listBits d + listBits a) ∧
      (0 < (σ : ℝ) * (input d a).value ↔ posSLP w) := by
  obtain ⟨hg, hp⟩ := hermiteQuery_spec hv hσ
  refine ⟨(programBits_bound _).trans ?_, hp.trans (posSLP_programBits _).symm⟩
  unfold hermiteWordBound
  dsimp only
  gcongr

end PlanarHgas.Slp.Emit
