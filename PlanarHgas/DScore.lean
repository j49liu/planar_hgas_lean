import PlanarHgas.DInput
import PlanarHgas.DGenerator
import PlanarHgas.DPortion
import PlanarHgas.CHMass

/-! The cofactor and a single summand take one counting level. The
full sum, with all arithmetic on polynomially many bits, takes two. -/
namespace PlanarHgas.CHR
open BitModel BitWords Finset

noncomputable def cofactorMod (N p : ℕ) :=
  generator p ^ mass N p (generator p) % max p 1

theorem cofactorMod_spec (N : ℕ) {p : ℕ} (hp : p.Prime) :
    cofactorMod N p = other N p % p := by
  rw [cofactorMod,max_eq_left hp.pos,product_residue hp (generator_spec hp).2]

theorem cofactorMod_one : DTime 1 (fun t : ℕ × ℕ => cofactorMod t.1 t.2) := by
  have h := FP.id (A := ℕ × ℕ)
  have g := generator_one.pre h.snd
  have k := mass_one.comp ((DTime.fp h.fst).pair ((DTime.fp h.snd).pair g))
  exact (g.pair (k.pair (.fp h.snd))).map powMod_fp

abbrev Coordinate := (Word × ℕ) × ℕ

noncomputable def contribution (u : Coordinate) :=
  let N := scaleLimit u.1.1
  let p := u.2
  if generator p < p then
    term ((N,p),cofactorMod N p,readMod (u.1.1,p),u.1.2)
  else 0

theorem contribution_one : DTime 1 contribution := by
  have h := FP.id (A := Coordinate)
  have t := (scaleLimit_fp.comp h.fst.fst).pair h.snd
  have y := cofactorMod_one.pre t
  have b := readMod_fp.comp (h.fst.fst.pair h.snd)
  have v := ((DTime.fp t).pair (y.pair (.fp (b.pair h.fst.snd)))).map term_fp
  have c := ((generator_one.pre h.snd).pair (.fp h.snd)).map (FP.id.fst.nlt FP.id.snd)
  apply (c.cond v (.fp (.const 0))).congr
  simp [contribution]

theorem tally_two : DTime 2 (fun t : Word × ℕ =>
    tally (scaleLimit t.1) (scaled (outputOf t.1) t.2)) := by
  apply (DTime.bigSum ((scaleLimit_fp.comp FP.id.fst).nadd (.const 1)) contribution_one).congr
  rintro ⟨w,j⟩
  rw [tally,Nat.primesLE_eq_filter_range,sum_filter]
  apply sum_congr rfl
  intro p hp
  simp only [contribution,generator_lt]
  split
  · next prime =>
    rw [cofactorMod_spec _ prime,readMod_spec _ prime.pos]
    exact term_eq (Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hp),prime⟩) _ _
  · rfl

theorem score_two : DTime 2 (fun t : Word × ℕ =>
    score (scaleLimit t.1) (scaled (outputOf t.1) t.2)) :=
  (tally_two.pair (.fp ((FP.const 32).nmul (scaleLimit_fp.comp FP.id.fst)))).map
    (FP.id.fst.nmod FP.id.snd)

end PlanarHgas.CHR
