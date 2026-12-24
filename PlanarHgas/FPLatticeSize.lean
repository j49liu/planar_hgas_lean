import PlanarHgas.FPLatticeVectors

/-! Uniform bounds used to protect the projection and rounding loops
on arbitrary list data. The checks are inactive on integral independent
prefixes. -/

namespace PlanarHgas.BitModel.Relation
open Lattice Subdivision DenseRat.Binary

variable {m n k : ℕ} {v : Vec m} {xs : List (Vec m)}

def Good (xs : List (Vec m)) (v : Vec m) :=
  (∀ x ∈ xs, Integral x) ∧ 0 < gram xs ∧ Integral v

def rowBits (m k : ℕ) := m * (2*k+5)
def dataBits (m n k : ℕ) := n * (rowBits m k + 1) + rowBits m k
def normBits (n : ℕ) := dotBits n n n
def stageBits (n : ℕ) := dataBits n n (residualBits n (normBits n))
def integerBits (n : ℕ) := n * (coeffBits n n (normBits n)+3)

@[fun_prop] theorem stageBits_poly : Poly stageBits := by
  unfold stageBits dataBits rowBits residualBits normBits dotBits
  fun_prop

@[fun_prop] theorem integerBits_poly : Poly integerBits := by
  unfold integerBits coeffBits coeffStep normBits dotBits
  fun_prop

theorem encode_bits (h : VecSized k v) : bits (encode v) ≤ rowBits m k := by
  have he := bits_map_le (f := id) (encode v) (k := 2*k+4) (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact bits_sized (h i))
  rw [List.map_id_fun,encode_length] at he
  exact he

theorem matrix_bits (h : ∀ x ∈ xs, VecSized k x) :
    bits (matrix xs) ≤ xs.length * (rowBits m k+1) :=
  bits_map_le xs (fun _ hx => encode_bits (h _ hx))

theorem sq_bound (h : bits (encode v) ≤ n) : sqLen v ≤ (2:ℚ)^normBits n := by
  have hv : VecSized n v := fun i =>
    (sized_bits _).mono ((bits_mem (List.mem_ofFn.mpr ⟨i,rfl⟩ : v i ∈ encode v)).trans h)
  have hm : m ≤ n := (encode_length v).symm.le.trans ((length_le _).trans h)
  apply (le_abs_self _).trans
  exact DenseRat.LongDivision.abs_sized (hv.sqLen_bits.mono
    (by unfold normBits dotBits; gcongr))

structure Budget (n : ℕ) (xs : List (Vec m)) (v : Vec m) : Prop where
  dim : m ≤ n
  len : xs.length ≤ n
  rows : ∀ x ∈ xs, sqLen x ≤ (2:ℚ)^normBits n
  rhs : sqLen v ≤ (2:ℚ)^normBits n

theorem budget_data (h : bits (data xs v) ≤ n) : Budget n xs v := by
  have hu : bits (matrix xs) ≤ n := (Nat.le_add_right _ _).trans h
  have hv : bits (encode v) ≤ n := (Nat.le_add_left _ _).trans h
  exact ⟨(encode_length v).symm.le.trans ((length_le _).trans hv),
    (matrix_length xs).symm.le.trans ((length_le _).trans hu),
    fun x hx => sq_bound ((bits_mem (List.mem_map_of_mem (f := encode) hx)).trans hu),
    sq_bound hv⟩

def stateAt (p ys : List (Vec m)) (v : Vec m) :=
  data (ys.map (residual p)) (residual p v)

def integersAt (p ys : List (Vec m)) (v : Vec m) :=
  coeffs (ys.map (residual p)) (residual p v)

variable {p ys : List (Vec m)}

theorem stage_width (hg : Good (p++ys) v) (hl : bits (data (p++ys) v) ≤ n) :
    bits (stateAt p ys v) ≤ stageBits n := by
  have hb := budget_data hl
  have hn := hb.len
  rw [List.length_append] at hn
  obtain ⟨hu,hv⟩ := prefix_vectors hg.1 hg.2.1 hb.rows hg.2.2 hb.rhs hn
  apply (Nat.add_le_add (matrix_bits hv) (encode_bits hu)).trans
  have hm := hb.dim
  have hy : ys.length ≤ n := (Nat.le_add_left _ _).trans hn
  rw [List.length_map]
  unfold stageBits dataBits rowBits
  gcongr

private theorem coeffs_length (xs : List (Vec m)) (v : Vec m) : (coeffs xs v).length = xs.length := by
  cases xs with
  | nil => simp [coeffs]
  | cons x xs =>
    rw [coeffs]
    rw [List.length_cons,coeffs_length _ _,List.length_map,List.length_cons]
termination_by xs.length
decreasing_by simp

theorem integer_width (hg : Good (p++ys) v) (hl : bits (data (p++ys) v) ≤ n) :
    bits (integersAt p ys v) ≤ integerBits n := by
  have hb := budget_data hl
  have hn := hb.len
  rw [List.length_append] at hn
  have hc := prefix_coefficients hg.1 hg.2.1 hb.rows hb.rhs hn
  have he := bits_map_le (f := id) (integersAt p ys v)
    (k := coeffBits m n (normBits n)+2) (fun z hz => by
      rw [id_eq,bits_int]
      exact Nat.add_le_add_right (hc z hz) _)
  rw [List.map_id_fun,integersAt,coeffs_length,List.length_map] at he
  have hm := hb.dim
  have hy : ys.length ≤ n := (Nat.le_add_left _ _).trans hn
  apply he.trans
  change ys.length * (coeffBits m n (normBits n)+3) ≤ _
  unfold integerBits coeffBits coeffStep
  gcongr

section
variable {A D : Type} [Width A] [Width D] [HasFuel A] [HasFuel D]

def protect (p : ℕ → ℕ) (x : A) (d₀ d : D) : D :=
  if bits d ≤ p (bits x) then d else d₀

omit [HasFuel A] [HasFuel D] in
theorem protect_bound {d₀ : D} (h : bits d₀ = 0) (p : ℕ → ℕ) (x : A) (d : D) :
    bits (protect p x d₀ d) ≤ p (bits x) := by
  unfold protect
  split <;> omega

theorem protect_fp {p : ℕ → ℕ} (h : Poly p) (d₀ : D) :
    FP (fun t : A × D => protect p t.1 d₀ t.2) := by
  obtain ⟨q,hq⟩ := h
  have hq' : FP (fun x : A => p (bits x)) :=
    (poly_ticks q).length.congr (by simp [hq])
  apply ((FP.id.snd.width.nle (hq'.comp FP.id.fst)).cond FP.id.snd (.const d₀)).congr
  simp [protect]

end

end PlanarHgas.BitModel.Relation
