import PlanarHgas.CircuitDisc

/-! Input words are little-endian within each magnitude block. An
out-of-range address supplies zero, exactly as in the field parser.
Offsets may depend on length, including at malformed lengths. -/

namespace PlanarHgas.Circuits.Arithmetic

open BitWords FixedField Polynomial

private def fetch (n i : ℕ) : TGate n :=
  if h : i < n then .input ⟨i,h⟩ else .const false

private theorem fetch_value {n : ℕ} {w : Word} (hw : w.length = n) (i : ℕ) :
    val w (fetch n i) = bitAt w i := by
  unfold fetch
  split
  · rfl
  · rename_i hi
    change false = _
    simp [bitAt,List.getElem?_eq_none (show w.length ≤ i by omega)]

private def digits (n m t : ℕ) (f : ℕ → ℕ) : List (Atom n) :=
  List.ofFn fun i : Fin m => ⟨fetch n (f i.val),false,t+i.val⟩

private theorem digits_value {n : ℕ} {w : Word} (hw : w.length = n)
    (m t : ℕ) (f : ℕ → ℕ) :
    total (digits n m t f) w =
      (2:ℤ)^t * magnitude (List.ofFn fun i : Fin m => bitAt w (f i.val)) := by
  induction m generalizing t f with
  | zero => simp [digits,magnitude]
  | succ m ih =>
    let g := fun i => f (i+1)
    have ht : digits n (m+1) t f = ⟨fetch n (f 0),false,t⟩ :: digits n m (t+1) g := by
      rw [digits,List.ofFn_succ]
      simp only [g,digits,Fin.val_zero,add_zero,Fin.val_succ]
      simp [add_assoc,add_comm 1]
    have he : (Atom.mk (fetch n (f 0)) false t).sign w = (bitAt w (f 0)).toNat := by
      rw [Atom.sign]
      simp only [fetch_value hw]
      cases bitAt w (f 0) <;> simp
    rw [ht,total_cons,ih,List.ofFn_succ,Atom.value,he]
    simp only [magnitude,List.foldr_cons,Nat.bit_val,Fin.val_zero,Fin.val_succ,g]
    push_cast
    ring

/-- Any selection of at most n+1 bits is an input magnitude. The
numbers used to address the bits need not themselves be circuit inputs. -/
theorem expanded_magnitude (m : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (hm : ∀ n, m n ≤ n+1) :
    Expanded (fun w => (magnitude (List.ofFn fun i : Fin (m w.length) =>
      bitAt w (f w.length i.val)) : ℝ)) := by
  refine ⟨X+1,0,fun n => ⟨digits n (m n) 0 (f n),?_,?_⟩⟩
  · simp only [eval_add,eval_X,eval_one]
    refine ⟨by simpa [digits] using hm n,?_,?_⟩
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact (Nat.zero_add _).le.trans (i.isLt.le.trans (hm n))
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      change Fits _ _ (fetch n _)
      unfold fetch
      split
      · exact .input
      · exact .const
  · intro w hw
    subst n
    rw [digits_value rfl]
    simp

theorem expanded_bit (i : ℕ → ℕ) :
    Expanded (fun w => ((bitAt w (i w.length)).toNat : ℝ)) := by
  have h := expanded_magnitude (fun _ => 1) (fun n _ => i n) (fun n => Nat.succ_pos n)
  simpa [List.ofFn_succ,magnitude,Nat.bit_val] using h

theorem expanded_integer (d j : ℕ) :
    Expanded (fun w => (integer w (width d w) j : ℝ)) := by
  let m := fun n => n / (4*(d+1)) - 1
  let start := fun n => (m n + 1) * j
  have hm (n) : m n ≤ n+1 :=
    (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.le_succ _))
  have ha := expanded_magnitude m (fun n i => start n + (i+1)) hm
  have hb := expanded_bit start
  have h := ha.mul (Expanded.one.add (hb.add hb).neg)
  convert h using 1
  funext w
  simp only [integer,signed,Pi.mul_apply,Pi.add_apply,Pi.neg_apply,Pi.one_apply]
  change ((if bitAt w (start w.length) then _ else _ : ℚ) : ℝ) = _
  unfold start m width
  split <;> simp_all

end PlanarHgas.Circuits.Arithmetic
