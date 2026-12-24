import PlanarHgas.BitReverseSize
import PlanarHgas.BitQuasiOdd
import PlanarHgas.BitAlgLength
import PlanarHgas.RatSize

/-!
# Bit lengths of the weighted reductions

The sizes below refer to the original input word. The reader accepts
leading zeros, unreduced fractions, and negative denominators.
-/
namespace PlanarHgas.BitWords
open Quasi.Input Subdivision GasInput IntegralField

private theorem readNat_bound {w : Word} {n : ℕ} (h : readNat w = some n) :
    n.size ≤ w.length := by
  unfold readNat at h
  split at h
  · contradiction
  · obtain rfl := Option.some.inj h
    exact Nat.size_le.mpr (magnitude_bound w)

private theorem rats_sized {ys : List Word} {xs : List ℚ} (h : readRats ys = some xs) :
    ∀ x ∈ xs, Sized (ys.map List.length).sum x := by
  induction ys using readRats.induct generalizing xs with
  | case1 => simp [readRats] at h; subst xs; simp
  | case2 => simp [readRats] at h
  | case3 u v ys ih =>
    rw [readRats] at h
    obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hz,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨a,b,ha,hb,hn,rfl⟩ := readRat_spec.mp hq
    have ha' := readInt_size ha
    have hb' := readInt_size hb
    simp only [List.map_cons,List.sum_cons]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Sized.of_frac hn (by omega) (by omega)
    · exact (ih hz x hx).mono (by omega)

theorem readQuasi_bounds {w : Word} {h : CheckedQuasi} (he : readQuasi w = some h) :
    h.val.p.size + h.val.q.size + h.val.δ.size ≤ w.length ∧
    h.val.left.length + h.val.right.length ≤ w.length ∧
    ∀ x ∈ h.val.left ++ h.val.right, Sized w.length x := by
  unfold readQuasi at he
  obtain ⟨ys,hu,he⟩ := Option.bind_eq_some_iff.mp he
  match ys with
  | [] | [_] | [_,_] => contradiction
  | a::b::k::ts =>
    obtain ⟨p,hp,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨q,hq,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨δ,hd,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨xs,hx,he⟩ := Option.bind_eq_some_iff.mp he
    simp only [splitQuasi] at he
    split at he
    · obtain rfl := Option.some.inj he
      dsimp only
      rw [← pack_unpack hu,length_pack,← List.length_append,List.take_append_drop]
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      have ha := readNat_bound hp
      have hb := readNat_bound hq
      have hc := readNat_bound hd
      have hl := readRats_length hx
      exact ⟨by omega,by omega,fun x hm => (rats_sized hx x hm).mono (by omega)⟩
    · contradiction

theorem readQuasi_degrees {w : Word} {h : CheckedQuasi} (he : readQuasi w = some h) (s t : ℚ) :
    h.val.degree ≤ w.length ∧
    (chart h.val.p s t h.val.angular).length ≤ 2*w.length+3 ∧
    (chart h.val.p s t h.val.radial).length ≤ 2*w.length+5 := by
  obtain ⟨ha,hb,hc⟩ := Data.size_bounds h.property s t
  have hl := (readQuasi_bounds he).2.1
  omega

private theorem pack_cons_size (a : Word) (xs : List Word) :
    (pack (a::xs)).length = 2*a.length + 1 + (pack xs).length := by
  rw [pack,List.length_append,length_frame]

private theorem rats_bound {B : ℕ} {xs : List ℚ} (h : ∀ x ∈ xs, Sized B x) :
    (pack (ratBlocks xs)).length ≤ xs.length*(4*B+10) := by
  induction xs with
  | nil => simp [ratBlocks,pack]
  | cons a xs ih =>
    have ht := ih (fun x hm => h x (List.mem_cons_of_mem _ hm))
    obtain ⟨ha,hb⟩ := h a List.mem_cons_self
    rw [ratBlocks,pack_cons_size,pack_cons_size,length_intWord,length_intWord,
      Int.natAbs_natCast,List.length_cons,Nat.succ_mul xs.length (4*B+10)]
    omega

private theorem sized_nat {n B : ℕ} (hn : n.size ≤ B) : Sized (B+1) (n:ℚ) := by
  simp [Sized]
  omega

private theorem sized_coeff {xs : List ℚ} {d L : ℕ} (h : ∀ x ∈ xs, Sized L x)
    (i : Fin (d+1)) : Sized (L+1) (Data.coeff xs i) := by
  unfold Data.coeff
  cases he : xs.reverse[i.val]? with
  | none => exact Sized.zero.mono (by omega)
  | some x =>
    apply (h x _).mono (Nat.le_succ _)
    exact List.mem_reverse.mp (List.mem_of_getElem? he)

def quasiGasCost (L : ℕ) :=
  (answerField false).length + (answerField true).length +
    (2*(L+1)+1 + 2*(L+1)*(4*(L+1+(L+1))+10))

theorem quasiToGas_length (w : Word) :
    (quasiToGas w).length ≤ quasiGasCost w.length := by
  have hfixed (yes : Bool) : (answerField yes).length ≤ quasiGasCost w.length := by
    cases yes <;> unfold quasiGasCost <;> omega
  cases he : readQuasi w with
  | none => rw [quasiToGas,he]; exact hfixed false
  | some h =>
    simp only [quasiToGas,he,weightedToGas]
    split
    · split
      · exact hfixed false
      · apply le_trans _ (Nat.le_add_left _ _)
        obtain ⟨hw,_,hc⟩ := readQuasi_bounds he
        have hd := (readQuasi_degrees he 1 1).1
        have hdp := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := h.val.degree))).trans hd
        let xs := List.ofFn h.val.output.2.1 ++ List.ofFn h.val.output.2.2
        have hxs : ∀ x ∈ xs, Sized (w.length+1+(w.length+1)) x := by
          intro x hx
          rcases List.mem_append.mp hx with ha | hb
          · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
            exact (sized_nat (n := h.val.q) (by omega)).mul
              (sized_coeff (fun x hm => hc x (List.mem_append_left _ hm)) i)
          · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
            exact (sized_nat (n := h.val.p) (by omega)).mul
              (sized_coeff (fun x hm => hc x (List.mem_append_right _ hm)) i)
        rw [fieldBits,pack_cons_size,length_natWord]
        exact Nat.add_le_add (show 2*(h.val.degree.size+1)+1 ≤ _ by omega)
          ((rats_bound hxs).trans (Nat.mul_le_mul_right _ (by
            rw [List.length_append,List.length_ofFn,List.length_ofFn]
            change h.val.degree+1+(h.val.degree+1) ≤ _
            omega)))
    · exact hfixed _

theorem quasiToIntegral_length (w : Word) :
    (quasiToIntegral w).length ≤ integralCost (quasiGasCost w.length) := by
  apply (gasToIntegral_length _).trans
  have h := quasiToGas_length w
  unfold integralCost
  dsimp only
  gcongr

theorem quasiToAlg_length (w : Word) :
    (quasiToAlg w).length ≤ reverseCost (integralCost (quasiGasCost w.length)) :=
  (integralToAlg_length _).trans (reverseCost_mono (quasiToIntegral_length w))

theorem typeToAlg_length (p q : ℕ) (w : Word) :
    (typeToAlg p q w).length ≤ max 12 (reverseCost (integralCost (quasiGasCost w.length))) := by
  have hz : (algBits 0 []).length = 12 := by decide
  unfold typeToAlg
  split
  · rw [hz]; exact le_max_left _ _
  · split
    · exact (quasiToAlg_length w).trans (le_max_right _ _)
    · rw [hz]; exact le_max_left _ _

open Slp.Emit in
theorem quasiToProgram_length (w : Word) :
    (quasiToProgram w).length ≤ hermiteWordBound (integralCost (quasiGasCost w.length)) :=
  (integralToProgram_length _).trans (hermiteWordBound_mono (quasiToIntegral_length w))

private theorem member_sized {x : ℚ} {xs : List ℚ} (hx : x ∈ xs) :
    Sized (widths xs) x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [show widths (a::xs) = width a + widths xs by simp [widths]]
    rcases List.mem_cons.mp hx with rfl | hm
    · unfold Sized width
      omega
    · exact (ih hm).mono (Nat.le_add_left _ _)

private theorem field_sized {w : Word} {g : FieldData} (he : readField w = some g) :
    (∀ i, Sized w.length (g.2.1 i)) ∧ (∀ i, Sized w.length (g.2.2 i)) := by
  have hb := readField_widths he
  constructor
  · intro i
    exact (member_sized (List.mem_ofFn.mpr ⟨i,rfl⟩ : g.2.1 i ∈ List.ofFn g.2.1)).mono (by omega)
  · intro i
    exact (member_sized (List.mem_ofFn.mpr ⟨i,rfl⟩ : g.2.2 i ∈ List.ofFn g.2.2)).mono (by omega)

private theorem size_mul (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  rw [Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp le_rfl) (Nat.size_le.mp le_rfl)

/-- B is a common bound on the three header sizes, the two list lengths
and the size of each numerator and denominator. -/
def weightedCost (B : ℕ) := 3*(2*(B+1)+1)+2*B*(4*B+10)

theorem weightedCost_mono {a b : ℕ} (hab : a ≤ b) : weightedCost a ≤ weightedCost b := by
  unfold weightedCost
  gcongr

private theorem weighted_length {h : Data} {B : ℕ}
    (hp : h.p.size ≤ B) (hq : h.q.size ≤ B) (hd : h.δ.size ≤ B)
    (hl : h.left.length ≤ B) (hr : h.right.length ≤ B)
    (hc : ∀ x ∈ h.left ++ h.right, Sized B x) :
    (quasiBits h).length ≤ weightedCost B := by
  rw [quasiBits,pack_cons_size,pack_cons_size,pack_cons_size,
    length_natWord,length_natWord,length_natWord]
  have hs := rats_bound hc
  rw [List.length_append] at hs
  have ht := hs.trans (Nat.mul_le_mul_right (4*B+10) (show h.left.length+h.right.length ≤ 2*B by
    omega))
  unfold weightedCost
  omega

theorem gasToQuasi_length (w : Word) :
    (gasToQuasi w).length ≤ weightedCost (w.length+1) := by
  cases he : readField w with
  | none => simp [gasToQuasi,he]
  | some g =>
    have hd : g.1 ≤ w.length := by have := (readField_size he).2; omega
    have hd' := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := g.1))).trans hd
    have hn := Nat.size_le_size (show g.1-1 ≤ g.1 by omega)
    have h1 : Nat.size 1 ≤ w.length+1 := by rw [show Nat.size 1 = 1 by decide]; omega
    obtain ⟨ha,hb⟩ := field_sized he
    simp only [gasToQuasi,he]
    apply weighted_length h1 h1 (show (g.1-1).size ≤ w.length+1 by omega)
    · simp only [unitType,List.length_reverse,List.length_ofFn]; omega
    · simp only [unitType,List.length_reverse,List.length_ofFn]; omega
    · intro x hx
      simp only [unitType,List.mem_append,List.mem_reverse,List.mem_ofFn] at hx
      rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact (ha i).mono (Nat.le_succ _)
      · exact (hb i).mono (Nat.le_succ _)

theorem gasToType_length (p q : ℕ) (w : Word) :
    (gasToType p q w).length ≤ weightedCost (p.size+q.size+w.length+1) := by
  cases he : readField w with
  | none => simp [gasToType,he]
  | some g =>
    have hd : g.1 ≤ w.length := by have := (readField_size he).2; omega
    have hd' := Nat.size_le.mpr (Nat.lt_two_pow_self (n := g.1+1))
    have hn : (p*q*(g.1+1)-(p+q)).size ≤ p.size+q.size+w.length+1 := by
      have hs := Nat.size_le_size (Nat.sub_le (p*q*(g.1+1)) (p+q))
      have ht := size_mul (p*q) (g.1+1)
      have hu := size_mul p q
      omega
    obtain ⟨ha,hb⟩ := field_sized he
    simp only [gasToType,he]
    apply weighted_length (show p.size ≤ _ by omega) (show q.size ≤ _ by omega) hn
    · simp only [inflate,List.length_reverse,List.length_ofFn]; omega
    · simp only [inflate,List.length_reverse,List.length_ofFn]; omega
    · intro x hx
      simp only [inflate,List.mem_append,List.mem_reverse,List.mem_ofFn] at hx
      rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact ((ha i).div (sized_nat (le_refl q.size))).mono (by omega)
      · exact ((hb i).div (sized_nat (le_refl p.size))).mono (by omega)

theorem integralToType_length (p q : ℕ) (w : Word) :
    (integralToType p q w).length ≤ weightedCost (p.size+q.size+fieldCost w.length+1) :=
  (gasToType_length p q _).trans (weightedCost_mono (by have := integralToGas_length w; omega))

theorem algToType_length (p q : ℕ) (w : Word) : (algToType p q w).length ≤
    weightedCost (p.size+q.size+fieldCost (algIntegralCost w.length)+1) :=
  (gasToType_length p q (algToGas w)).trans
    (weightedCost_mono (by have := algToGas_length w; omega))

theorem ssrToType_length (p q : ℕ) (w : Word) : (ssrToType p q w).length ≤
    weightedCost (p.size+q.size+fieldCost (algIntegralCost (12+13*w.length))+1) :=
  (gasToType_length p q (ssrToGas w)).trans
    (weightedCost_mono (by have := ssrToGas_length w; omega))

theorem algToQuasi_length (w : Word) : (algToQuasi w).length ≤
    weightedCost (fieldCost (algIntegralCost w.length)+1) :=
  (gasToQuasi_length (algToGas w)).trans
    (weightedCost_mono (Nat.add_le_add_right (algToGas_length w) _))

section ChartSize
open DenseRat

variable {a b : List ℚ} {B C p q k : ℕ} {s t : ℚ} {f : Form}

private theorem sized_add_list (ha : ∀ x ∈ a, Sized B x) (hb : ∀ x ∈ b, Sized C x) :
    ∀ x ∈ add a b, Sized (B+C+1) x := by
  induction a generalizing b with
  | nil => exact fun x hx => (hb x hx).mono (by omega)
  | cons x a ih =>
    cases b with
    | nil => exact fun y hy => (ha y hy).mono (by omega)
    | cons y b =>
      rw [add]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (ha x List.mem_cons_self).add (hb y List.mem_cons_self)
      · exact ih (fun _ h => ha _ (List.mem_cons_of_mem _ h))
          (fun _ h => hb _ (List.mem_cons_of_mem _ h)) z hz

private theorem pow_small (hs : s ∈ 0::flags) (n : ℕ) : Sized 1 (signPow s n) := by
  simp [flags] at hs
  rcases hs with rfl | rfl | rfl
  · rw [signPow_eq]
    cases n with
    | zero => rw [pow_zero]; exact Sized.one
    | succ n => rw [zero_pow (by omega)]; exact Sized.zero
  · rw [signPow_eq,one_pow]; exact Sized.one
  · rw [signPow,if_neg (by norm_num),if_pos rfl]
    split
    · exact Sized.one
    · exact Sized.one.neg

private theorem chart_small (hs : s ∈ 0::flags) (ht : t ∈ 0::flags)
    (hf : ∀ m ∈ f, Sized B m.c) (p : ℕ) :
    Sized ((B+3)*f.length+1) (atPoint f s t) ∧
    ∀ x ∈ chart p s t f, Sized ((B+3)*f.length+1) x := by
  induction f with
  | nil =>
    simp only [atPoint,chart,List.length_nil,mul_zero,zero_add,List.map_nil,List.sum_nil]
    exact ⟨Sized.zero,by simp⟩
  | cons m f ih =>
    obtain ⟨ha,hb⟩ := ih (fun _ h => hf _ (List.mem_cons_of_mem _ h))
    have hc := ((hf m List.mem_cons_self).mul (pow_small hs m.i)).mul (pow_small ht m.j)
    rw [List.length_cons, Nat.mul_succ,show (B+3)*f.length+(B+3)+1 =
      B+1+1+((B+3)*f.length+1)+1 by omega]
    refine ⟨hc.add ha,?_⟩
    rw [chart]
    apply sized_add_list _ hb
    intro x hx
    simp only [shift,List.mem_append,List.mem_replicate,List.mem_singleton] at hx
    rcases hx with ⟨_,rfl⟩ | rfl
    · exact Sized.zero.mono (by omega)
    · exact hc

private theorem fromList_sized (ha : ∀ x ∈ a, Sized B x) (p q k : ℕ) :
    (fromList p q k a).length = a.length ∧
    ∀ m ∈ fromList p q k a, Sized (B+1) m.c := by
  unfold fromList
  cases h : a.length with
  | zero => simp
  | succ n =>
    refine ⟨List.length_ofFn,?_⟩
    intro m hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    exact sized_coeff ha i

private theorem scaled_terms_sized {c : ℚ} (hc : Sized C c) (hf : ∀ m ∈ f, Sized B m.c)
    (i j : ℕ) : ∀ m ∈ times c i j f, Sized (C+B) m.c := by
  intro m hm
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  exact hc.mul (hf t ht)

def chartBits (L : ℕ) := (L+1+(L+1)+3)*L+1

/-- Both the axis evaluations and all coefficients of the four
univariate sign queries have polynomial bit size. -/
theorem readQuasi_chartBits {w : Word} {h : CheckedQuasi} (he : readQuasi w = some h)
    (hf : f = h.val.angular ∨ f = h.val.radial)
    (hs : s ∈ 0::flags) (ht : t ∈ 0::flags) :
    Sized (chartBits w.length) (atPoint f s t) ∧
    ∀ x ∈ chart h.val.p s t f, Sized (chartBits w.length) x := by
  obtain ⟨hw,hl,hx⟩ := readQuasi_bounds he
  have hp := sized_nat (show h.val.p.size ≤ w.length by omega)
  have hq := sized_nat (show h.val.q.size ≤ w.length by omega)
  obtain ⟨ha,ha'⟩ := fromList_sized (a := h.val.left)
    (fun _ hm => hx _ (List.mem_append_left _ hm)) h.val.p h.val.q (h.val.p+h.val.δ)
  obtain ⟨hb,hb'⟩ := fromList_sized (a := h.val.right)
    (fun _ hm => hx _ (List.mem_append_right _ hm)) h.val.p h.val.q (h.val.q+h.val.δ)
  have hlen : f.length ≤ w.length := by
    rcases hf with rfl | rfl <;>
      simp only [Data.angular,Data.radial,angularForm,radialForm,times,List.length_append,
        List.length_map,Data.first,Data.second,ha,hb] <;> omega
  have hc : ∀ m ∈ f, Sized (w.length+1+(w.length+1)) m.c := by
    rcases hf with rfl | rfl
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact scaled_terms_sized hp hb' 1 0 _ hm
      · exact scaled_terms_sized hq.neg ha' 0 1 _ hm
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact scaled_terms_sized hq ha' (2*h.val.q-1) 0 _ hm
      · exact scaled_terms_sized hp hb' 0 (2*h.val.p-1) _ hm
  obtain ⟨hu,hv⟩ := chart_small hs ht hc h.val.p
  exact ⟨hu.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) _),
    fun x hmem => (hv x hmem).mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) _)⟩

end ChartSize

end PlanarHgas.BitWords
