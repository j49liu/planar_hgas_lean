import PlanarHgas.CHProduct
import PlanarHgas.FOCounting

/-! A succinct input to a uniform majority circuit. Its bit at any
address needs a single modular program evaluation or a single sequence
of modular squarings, with no computation of the full output. -/

namespace PlanarHgas.CHR

open BitWords FixedField Slp Finset

def squares (a p : ℕ) : Word → ℕ
  | [] => 1 % p
  | b::bs =>
    let r := squares a p bs
    (r*r % p * (if b then a else 1)) % p

theorem squares_spec (a p : ℕ) (w : Word) : squares a p w = a ^ magnitude w % p := by
  induction w with
  | nil => simp [squares,magnitude]
  | cons b bs ih =>
    change _ = a ^ Nat.bit b (magnitude bs) % p
    rw [squares,ih,Nat.bit_val,pow_add, two_mul,pow_add, ← Nat.mul_mod,
      Nat.mod_mul_mod]
    cases b <;> simp

theorem squares_bound (a p : ℕ) (hp : 0 < p) (w : Word) : squares a p w < p := by
  rw [squares_spec]
  exact Nat.mod_lt _ hp

def radix (N : ℕ) := (N+2)^4

def address (N a e p r : ℕ) :=
  r + radix N * (p + radix N * (e + radix N * a))

def tableBit {n : ℕ} (P : Program n) (j : ℕ) : Bool :=
  let B := radix (cutoff n)
  let r := j % B
  let p := j / B % B
  let e := j / B / B % B
  let a := j / B / B / B
  if p = 0 then false else
  if e = 0 then decide (r < (residue p P).toNat)
  else decide (r < squares a p (natWord (e-1)))

def table {n : ℕ} (P : Program n) : Word :=
  List.ofFn fun i : Fin (radix (cutoff n)^4) => tableBit P i.val

theorem table_length {n : ℕ} (P : Program n) :
    (table P).length = radix (cutoff n)^4 := List.length_ofFn

theorem radix_bound (n : ℕ) : radix (cutoff n) ≤ 2^((2*n+12)*4) := by
  have ht : 2 ≤ cutoff n := by
    rw [cutoff_eq]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2*n+11 by omega)
  rw [radix,pow_mul]
  apply Nat.pow_le_pow_left
  rw [cutoff_eq,show 2*n+12 = 2*n+11+1 by omega,pow_succ 2 (2*n+11)]
  rw [cutoff_eq] at ht
  omega

theorem table_bound {n : ℕ} (P : Program n) :
    (table P).length ≤ 2^((2*n+12)*16) := by
  rw [table_length,show (2*n+12)*16 = ((2*n+12)*4)*4 by ring,pow_mul]
  exact Nat.pow_le_pow_left (radix_bound n) _

private theorem join_lt {B x y k : ℕ} (hx : x < B) (hy : y < B^k) :
    x+B*y < B^(k+1) := by
  have hh := Nat.mul_le_mul_left B hy
  rw [Nat.mul_succ] at hh
  rw [pow_succ']
  omega

private theorem address_lt {N a e p r : ℕ} (ha : a < radix N) (he : e < radix N)
    (hp : p < radix N) (hr : r < radix N) : address N a e p r < radix N ^ 4 :=
  join_lt hr (join_lt hp (join_lt he (by simpa using ha : a < radix N ^ 1)))

private theorem get_bit {n j : ℕ} (f : ℕ → Bool) (hj : j < n) :
    bitAt (List.ofFn (fun i : Fin n => f i.val)) j = f j := by
  simp [bitAt,hj]

theorem table_get {n a e p r : ℕ} (P : Program n) (ha : a < radix (cutoff n))
    (he : e < radix (cutoff n)) (hp : p < radix (cutoff n)) (hr : r < radix (cutoff n))
    (hp' : 0 < p) :
    bitAt (table P) (address (cutoff n) a e p r) = true ↔
      r < (if e = 0 then (P.output % (p : ℤ)).toNat else a^(e-1)%p) := by
  have hi := address_lt ha he hp hr
  have hb : 0 < radix (cutoff n) := by omega
  rw [table,get_bit (tableBit P) hi]
  simp only [tableBit,address,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hb,
    Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt he,
    Nat.div_eq_of_lt hr,Nat.div_eq_of_lt hp,Nat.div_eq_of_lt he,zero_add,
    if_neg hp'.ne',residue_spec,squares_spec,magnitude_natWord]
  split <;> simp

def lookup (w : Word) (N a e p : ℕ) :=
  ∑ r ∈ range N, if bitAt w (address N a e p r) then 1 else (0 : ℕ)

theorem radix_large (N : ℕ) : N*N*(N+1)+2*N+2 < radix N := by
  unfold radix
  nlinarith [Nat.zero_le (N^3),Nat.zero_le (N^4)]

theorem lookup_table {n a e p : ℕ} (P : Program n) (ha : a < radix (cutoff n))
    (he : e < radix (cutoff n)) (hp : p ≤ cutoff n) (hp' : 0 < p) :
    lookup (table P) (cutoff n) a e p =
      if e = 0 then (P.output % (p : ℤ)).toNat else a^(e-1)%p := by
  let x := if e = 0 then (P.output % (p : ℤ)).toNat else a^(e-1)%p
  have hx : x ≤ cutoff n := by
    unfold x
    split
    · have := Int.emod_lt_of_pos P.output (show (0:ℤ) < p by omega)
      omega
    · exact (Nat.mod_lt _ hp').le.trans hp
  have ht := radix_large (cutoff n)
  have hh : (range (cutoff n)).filter
      (fun r => bitAt (table P) (address (cutoff n) a e p r) = true) = range x := by
    ext r
    simp only [mem_filter,mem_range]
    by_cases h : r < cutoff n
    · exact (and_iff_right h).trans (table_get P ha he (by omega) (by omega) hp')
    · exact iff_of_false (fun h' => h h'.1) (by omega)
  rw [lookup,sum_boole,hh,card_range,Nat.cast_id]

end PlanarHgas.CHR
