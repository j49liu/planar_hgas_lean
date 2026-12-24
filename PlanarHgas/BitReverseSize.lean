import PlanarHgas.BitReverse
import PlanarHgas.BitSsrSize
import PlanarHgas.SampleLabelSize

/-!
# Output length of the binary reduction from INTSIGN to ALGSUM

Each upper-half-plane pole contributes one summand. Its label contains
two rational endpoints and one copy of the integer polynomial for all
imaginary parts. The estimates include both layers of binary framing.
-/

namespace PlanarHgas.BitWords

open Polynomial DenseRat Slp.Emit Subdivision

variable {a d : List ℤ} {n τ : ℕ}

private theorem coefficient_section (a : List ℤ) (h : bits a ≤ τ) :
    (pack (intBlocks a)).length ≤ a.length * (2*τ + 5) := by
  induction a with
  | nil => simp [intBlocks, pack]
  | cons z a ih =>
    rw [bits, max_le_iff] at h
    have hz : z.natAbs.size ≤ τ :=
      (Nat.size_le.mpr Nat.lt_log2_self).trans h.1
    specialize ih h.2
    change (pack (intWord z :: intBlocks a)).length ≤ _
    rw [length_pack_cons, length_intWord, List.length_cons, Nat.succ_mul a.length]
    omega

private theorem unit_summand {u v : ℚ} {k : ℕ} (hu : Sized k u) (hv : Sized k v)
    (hl : a.length ≤ n) (hb : bits a ≤ τ) :
    (summandBits (1,a,u,v)).length ≤ 34 + 8*k + n*(2*τ+5) := by
  have h := (coefficient_section a hb).trans (Nat.mul_le_mul_right _ hl)
  simp only [summandBits, ratBlocks, List.cons_append, List.nil_append, length_pack_cons,
    length_intWord, Int.natAbs_natCast, show (1 : ℚ).num.natAbs.size = 1 by decide,
    show (1 : ℚ).den.size = 1 by decide]
  unfold Sized at hu hv
  omega

/-- Length of the inner frame for a summand with coefficient one. -/
def residueTermCost (n τ : ℕ) :=
  34 + 8 * endpointWidth n τ + (n^2 + 1) * (2 * baseWidth n τ + 5)

theorem residueTermCost_mono {m t : ℕ} (hm : m ≤ n) (ht : t ≤ τ) :
    residueTermCost m t ≤ residueTermCost n τ := by
  have he := endpointWidth_mono hm ht
  have hb := baseWidth_mono hm ht
  unfold residueTermCost
  gcongr

theorem residueTerm_length (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    (hn : (intPoly d).natDegree ≤ n) (ha : bits a ≤ τ) (hd : bits d ≤ τ)
    {c : Point} (hc : c ∈ samples d (precision a d)) :
    (summandBits (residueTerm a d c)).length ≤ residueTermCost n τ := by
  obtain ⟨hu, hw⟩ := residueTerm_size hv hs hn ha hd hc
  obtain ⟨hl, hb⟩ := baseList_size hv hs hn ha hd
  exact unit_summand hu hw hl hb

private theorem upperTerms_length (f : Point → Summand) (cs : List Point)
    (h : ∀ c ∈ cs, (summandBits (f c)).length ≤ n) :
    (pack ((upperTerms f cs).map summandBits)).length ≤
      (upperTerms f cs).length * (2*n+1) := by
  induction cs with
  | nil => simp [upperTerms, pack]
  | cons c cs ih =>
    specialize ih (fun z hz => h z (List.mem_cons_of_mem c hz))
    rw [upperTerms]
    split
    · have hc := h c List.mem_cons_self
      rw [List.map_cons, length_pack_cons, List.length_cons, Nat.succ_mul (upperTerms f cs).length]
      omega
    · exact ih

private theorem offset_zero (ts : List Summand) :
    (algBits 0 ts).length = 12 + (pack (ts.map summandBits)).length := by
  simpa using length_algBits_integer 0 ts

theorem simpleTerms_length (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable)
    (hn : (intPoly d).natDegree ≤ n) (ha : bits a ≤ τ) (hd : bits d ≤ τ) :
    (algBits 0 (simpleTerms a d)).length ≤ 12 + n * (2 * residueTermCost n τ + 1) := by
  obtain ⟨_, _, _, hc⟩ := simpleTerms_spec hv hs
  have hl : (simpleTerms a d).length ≤ n := by omega
  rw [offset_zero]
  apply Nat.add_le_add_left
  exact (upperTerms_length (residueTerm a d) (samples d (precision a d))
    (fun _ h => residueTerm_length hv hs hn ha hd h)).trans (Nat.mul_le_mul_right _ hl)

/-- A polynomial in the bit length of the complete INTSIGN word. -/
def reverseCost (L : ℕ) := 12 + L * (2 * residueTermCost L (hermiteBits L L) + 1)

theorem reverseCost_mono {L M : ℕ} (h : L ≤ M) : reverseCost L ≤ reverseCost M := by
  have hr := residueTermCost_mono h (hermiteBits_mono h h)
  unfold reverseCost
  gcongr

private theorem empty_length (L : ℕ) : (algBits 0 []).length ≤ reverseCost L := by
  rw [offset_zero]
  exact Nat.add_le_add_left (Nat.zero_le _) _

theorem integralTerms_length {L : ℕ} (h : listBits d + listBits a ≤ L) :
    (algBits 0 (integralTerms a d)).length ≤ reverseCost L := by
  rw [integralTerms]
  split
  · rename_i hv
    have hv' : (pair (a,d)).valid := (validPair_spec _ _).mp hv
    obtain ⟨hr, _, hs, hn⟩ := hermite_spec a d hv'
    have hd := (listBits_bounds d).2.trans ((Nat.le_add_right _ _).trans h)
    have ha := (listBits_bounds a).2.trans ((Nat.le_add_left _ _).trans h)
    have hg : (intPoly d).natDegree ≤ L := by
      rw [← Slp.Emit.degree_eq]
      exact (degree_le_length _).trans ((listBits_bounds d).1.trans
        ((Nat.le_add_right _ _).trans h))
    obtain ⟨ca,cd⟩ := hermite_bits hv' (coeff_le_of_bits ha) (coeff_le_of_bits hd)
    have hb := hermiteBits_mono hg (le_refl L)
    exact simpleTerms_length (a := (hermite a d).1) (d := (hermite a d).2)
      hr hs (hn.trans hg) (ca.trans hb) (cd.trans hb)
  · exact empty_length _

/-- The same bound covers malformed words, invalid pairs and repeated poles. -/
theorem integralToAlg_length (w : Word) :
    (integralToAlg w).length ≤ reverseCost w.length := by
  cases he : readPair w with
  | none =>
    rw [integralToAlg, he]
    exact empty_length _
  | some p =>
    obtain ⟨a,d⟩ := p
    rw [integralToAlg, he]
    exact integralTerms_length (readPair_listBits he)

theorem gasToAlg_length (w : Word) :
    (gasToAlg w).length ≤ reverseCost (GasInput.integralCost w.length) :=
  (integralToAlg_length _).trans (reverseCost_mono (gasToIntegral_length w))

end PlanarHgas.BitWords
