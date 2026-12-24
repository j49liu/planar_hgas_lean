import PlanarHgas.FPCharpolyPowers

/-! Integer characteristic polynomials in ascending coefficient order.
The algorithm uses power traces and Newton's identities. The proof of
the running time applies to every list, including nonsquare inputs. -/
namespace PlanarHgas.BitModel
open DenseRat Char Polynomial

def charpolyList (v : List (List ℤ)) : List ℤ :=
  (vietaList (powerTrace (matrix v)) v.length).map Rat.num

private theorem vieta_size (v : Rows) :
    bits (vietaList (powerTrace (matrix v)) v.length) ≤
      (v.length+1) * (v.length*(v.length+bits v+1)+7) := by
  let b := v.length*(v.length+bits v+1)
  have h (i : ℕ) : ((matrix v).charpoly.coeff i).natAbs ≤ 2^b := by
    have h := charpoly_bound (matrix_bound v) i
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  apply (list_bits_bound (k := b+6) (u := vietaList (powerTrace (matrix v)) v.length)
    (by
      intro q hq
      obtain ⟨i,hi,he⟩ := List.getElem_of_mem hq
      have hm := vieta_coeff (matrix v) i
      rw [List.getElem?_eq_getElem hi,Option.getD_some,he] at hm
      rw [hm,bits_rat,Rat.num_intCast,Rat.den_intCast]
      have hs := (Nat.size_le_size (h i)).trans_eq Nat.size_pow
      norm_num [Nat.size_one]
      omega)).trans_eq
  rw [vietaList_length]

theorem charpolyList_fp : FP charpolyList := by
  have hb : Small (fun v : Rows => bits v) :=
    ⟨FP.id.width,X,fun _ => by rw [eval_X]⟩
  have ht := dimension.mul ((dimension.add hb).add (.const 1))
  obtain ⟨p,hp⟩ := ((dimension.add (.const 1)).mul (ht.add (.const 7))).bound
  exact FP.id.num.map.comp (trace_term.vieta dimension p
    (fun v => (vieta_size v).trans (hp v)))

theorem charpolyList_matrix (v : Rows) : intPoly (charpolyList v) = (matrix v).charpoly := by
  ext i
  rw [coeff_intPoly,charpolyList,List.getElem?_map]
  have h := congrArg Rat.num (vieta_coeff (matrix v) i)
  rw [Rat.num_intCast] at h
  rw [← h]
  cases (vietaList (powerTrace (matrix v)) v.length)[i]? <;> rfl

theorem charpolyList_spec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    intPoly (charpolyList (List.ofFn fun i => List.ofFn (M i))) = M.charpoly :=
  (charpolyList_matrix (table M)).trans (matrix_table M)

end PlanarHgas.BitModel
