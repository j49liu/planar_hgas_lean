import PlanarHgas.HermiteTime
import PlanarHgas.IntegralProgramSize

/-!
# A total Hermite reduction on framed binary inputs

Malformed words and zero denominators reject. The successful branch is
the actual integer list function `DenseRat.hermite`, followed by the
existing encoder. Each framing step allows a quadratic binary charge,
covering both block conversion and scanning the remaining list.
-/

namespace PlanarHgas.DenseRat.Binary

open Elimination BitWords Slp.Emit
variable {w : Word} {A D : List ℤ} {L : ℕ}

private theorem inputBox (h : listBits A ≤ L) : Box (L+1) (asRat A) := by
  obtain ⟨hl,hb⟩ := listBits_bounds A
  have hd : (intPoly A).natDegree ≤ L := by
    rw [← degree_eq]
    exact (degree_le_length _).trans (hl.trans h)
  have hf := integer_data hd (bits_bound A)
  exact ⟨by simpa [asRat] using (hl.trans h).trans (Nat.le_succ _),
    hf.fits.mono (Nat.succ_le_succ (hb.trans h))⟩

theorem hermiteRun_bound (h : readPair w = some (A,D)) (hne : lc (asRat D) ≠ 0) :
    (hermiteRun A D).2 ≤ hermiteCost (w.length+1) ∧
      (pairBits (hermiteRun A D).1).length ≤ hermiteOutput (w.length+1) := by
  have hl := readPair_listBits h
  exact rationalRun_bound (inputBox ((Nat.le_add_left _ _).trans hl))
    (inputBox ((Nat.le_add_right _ _).trans hl)) ((lc_ne_zero_iff _).mp hne)

def frameCost (n : ℕ) := 16*(n+1)*wordCost (n+1)

theorem frameCost_mono {n m : ℕ} (h : n ≤ m) : frameCost n ≤ frameCost m :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ h))
    (wordCost_mono (Nat.succ_le_succ h))

def runWord (w : Word) : Option Word × ℕ :=
  let t := frameCost w.length
  match readPair w with
  | none => (none,t)
  | some (a,d) =>
    let c := t + visit (asRat d) (asRat d)
    if lc (asRat d) = 0 then (none,c)
    else
      let v := hermiteRun a d
      let r := pairBits v.1
      (some r,c + v.2 + frameCost r.length)

theorem runWord_eq (h : readPair w = some (A,D)) (hne : intPoly D ≠ 0) :
    (runWord w).1 = some (pairBits (hermite A D)) := by
  have hn : lc (asRat D) ≠ 0 := by
    rw [lc_ne_zero_iff,← cast_intPoly]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℝ)).mpr hne
  simp only [runWord,h,if_neg hn,hermiteRun_eq]

def wordBound (L : ℕ) := frameCost L + visitBound (L+1) + hermiteCost (L+1) +
  frameCost (hermiteOutput (L+1))

theorem runWord_bound (w : Word) : (runWord w).2 ≤ wordBound w.length := by
  unfold runWord wordBound
  cases h : readPair w with
  | none => exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  | some p =>
    obtain ⟨a,d⟩ := p
    have hd := inputBox ((Nat.le_add_right _ _).trans (readPair_listBits h))
    have hv := visit_le hd hd
    dsimp only
    split
    · exact (Nat.add_le_add_left hv _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    rename_i hn
    obtain ⟨ht,hl⟩ := hermiteRun_bound h hn
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hv _) ht) (frameCost_mono hl)

end PlanarHgas.DenseRat.Binary
