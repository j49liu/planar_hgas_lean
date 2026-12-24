import PlanarHgas.FOComparison
import PlanarHgas.CircuitBinary
import PlanarHgas.QEFamily

/-! The fixed-width parser. Both signs of a zero magnitude give zero.
The length test and all denominator tests are part of the circuit. -/

namespace PlanarHgas.Circuits.FO

open BitWords FixedField Finset QE
open scoped Classical

private theorem magnitude_sum (n : ℕ) (f : ℕ → Bool) :
    magnitude (List.ofFn fun i : Fin n => f i.val) =
      ∑ i ∈ range n, if f i then 2^i else 0 := by
  induction n generalizing f with
  | zero => simp [magnitude]
  | succ n ih =>
    rw [List.ofFn_succ]
    change Nat.bit (f 0) (magnitude (List.ofFn fun i : Fin n => f (i.val+1))) = _
    have he := ih (fun i => f (i+1))
    rw [he,sum_range_succ',Nat.bit_val,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp [pow_succ',mul_ite]
    · cases f 0 <;> simp

private theorem present_digits {m u : Word → ℕ} (hm : Value majority root m)
    (hu : Value majority root u) :
    Presented (fun w => (magnitude (List.ofFn fun i : Fin (m w) =>
      bitAt w (u w + (i.val+1))) : ℝ)) := by
  let p : Powers :=
    { count := m
      limit := m
      exponent := Prod.snd
      active := fun a => bitAt a.1 (u a.1 + (a.2+1)) = true
      num := hm
      top := hm
      exp := .snd
      test := (hu.fst.add (Value.snd.add (.const 1))).read
      bound := fun _ _ h => h.le }
  refine ⟨p,Powers.single (fun _ => False) (.const _ _ False),fun w => ?_⟩
  have ht := magnitude_sum (m w) (fun i => bitAt w (u w + (i+1)))
  dsimp only
  rw [ht]
  simp [Powers.total,Powers.term,p,Powers.single]

theorem length_value : Value majority root List.length := .name (.var rfl)

theorem width_value (d : ℕ) : Value majority root (FixedField.width d) :=
  (length_value.div (.const (4*(d+1)))).sub (.const 1)

theorem present_integer (d j : ℕ) :
    Presented (fun w => (integer w (FixedField.width d w) j : ℝ)) := by
  let start := fun w => (FixedField.width d w + 1)*j
  have hs : Value majority root start := ((width_value d).add (.const 1)).mul (.const j)
  have ha := present_digits (width_value d) hs
  have hb := Presented.indicator (fun w => bitAt w (start w) = true) hs.read
  have h := ha.mul (Presented.one.add (hb.add hb).neg)
  convert h using 1
  funext w
  simp only [integer,signed,Pi.mul_apply,Pi.add_apply,Pi.neg_apply,Pi.one_apply]
  unfold start
  split <;> simp_all

theorem binary_presented (d : ℕ) : binaryRing d ≤ presentedRing := by
  apply Subring.closure_le.mpr
  rintro f ⟨j,rfl⟩
  exact present_integer d j

theorem binary_positive {d : ℕ} {f : Word → ℝ} (h : f ∈ binaryRing d) :
    Decides majority (fun w => 0 < f w) :=
  decides_iff.mpr (root_tuples_iff.mpr (Presented.positive (binary_presented d h)))

theorem binary_disc {d : ℕ} {P : Word → Prop} (h : Disc (binaryRing d) P) :
    Bare majority root P := by
  induction h with
  | leaf h =>
    obtain ⟨c,rfl⟩ := h
    exact .const _ _ c
  | branch f _ _ _ hl he hu =>
    have hf : Presented f.val := binary_presented d f.property
    have hneg : Bare majority root (fun w => f.val w < 0) := hf.neg.positive.congr (by simp)
    exact hneg.ite hl (hf.positive.ite hu he)

private theorem valid_shape (d : ℕ) : Bare majority root
    (fun w => 0 < d ∧ 0 < FixedField.width d w ∧ w.length = FixedField.size d (FixedField.width d w)) :=
  (Bare.const _ _ (0 < d)).and (((Value.const 0).lt (width_value d)).and
    (length_value.eq (((width_value d).add (.const 1)).mul (.const (4*(d+1))))))

private theorem denominators (d : ℕ) :
    Bare majority root (fun w => ∀ (row : Bool) (i : Fin (d+1)),
      integer w (FixedField.width d w) (slot d row i.val true) ≠ 0) := by
  apply binary_disc (d := d)
  apply Disc.all
  intro row
  apply Disc.all
  intro i
  exact ((regular_integer d (slot d row i.val true)).eqZero.map Not).congr
    (fun _ => by simp)

theorem decoded {d : ℕ} {P : Coeff d → Coeff d → Prop}
    (h : Disc (binaryRing d) (fun w =>
      P (coefficients d (FixedField.width d w) w false)
        (coefficients d (FixedField.width d w) w true))) :
    Decides majority (fun w => ∃ a b, FixedField.read d w = some (a,b) ∧ P a b) := by
  apply decides_iff.mpr
  apply root_tuples_iff.mpr
  apply (((valid_shape d).and (denominators d)).and (binary_disc h)).congr
  intro w
  simp only [FixedField.read]
  split
  · rename_i hvalid
    obtain ⟨hd,hm,hl,hn⟩ := hvalid
    simp only [Option.some.injEq,Prod.mk.injEq]
    constructor
    · exact fun hp => ⟨_,_,⟨rfl,rfl⟩,hp.2⟩
    · rintro ⟨a,b,⟨rfl,rfl⟩,hp⟩
      exact ⟨⟨⟨hd,hm,hl⟩,hn⟩,hp⟩
  · rename_i hinvalid
    exact iff_of_false (fun ⟨⟨⟨hd,hm,hl⟩,hn⟩,_⟩ => hinvalid ⟨hd,hm,hl,hn⟩)
      (fun ⟨_,_,hbad,_⟩ => by contradiction)

end PlanarHgas.Circuits.FO
