import PlanarHgas.FPUnary
import PlanarHgas.NewtonQuery

/-! The step count and precision for quotient-algebra iteration.
Only the binary representation of the power of two is constructed. -/
namespace PlanarHgas.BitModel
open Polynomial Newton

variable {A : Type} [Width A] {n b c : A → ℕ}

theorem Small.sigma (hn : Small n) (hb : Small b) :
    Small (fun x => sigma0 (n x) (b x)) :=
  hn.mul (hb.add ((Small.const 2).mul (hn.add (.const 1)).clog))

theorem Small.residue (hn : Small n) (hb : Small b) (hc : Small c) :
    Small (fun x => p2 (n x) (sigma0 (n x) (b x)) (b x) (c x)) :=
  (hn.clog.add hc).add ((hn.sub (.const 1)).mul ((hb.add (.const 2)).add (hn.sigma hb)))

theorem Small.scaleBits (hn : Small n) (hb : Small b) :
    Small (fun x => Newton.scaleBits (n x) (b x)) := by
  simp only [Newton.scaleBits,sq]
  exact ((((hn.mul hn).add ((Small.const 2).mul hn)).sub (.const 2)).mul hb).add
    ((hn.mul (hn.sub (.const 1))).mul (hb.add (.const 2)))

theorem Small.separation (hn : Small n) (hb : Small b) (hc : Small c) :
    Small (fun x => separationBits (n x) (b x) (c x)) :=
  hn.add (((hn.scaleBits hb).add hn.clog).add (hn.residue hb hc)).clog


theorem Small.steps [HasFuel A] (hn : Small n) (hb : Small b) (hc : Small c) :
    Small (fun x => Newton.steps (n x) (b x) (c x)) := by
  have h := (hn.separation hb hc).powTwo
  have hp := (hn.residue hb hc).fp
  exact ((((hn.sigma hb).add ((Small.const 2).mul hb)).add (.const 3)).add (.const 1)).add
    ((((h.nadd (.const 2)).nadd hp).nadd ((Small.const 2).mul hn).clog.fp).clog)

end PlanarHgas.BitModel
