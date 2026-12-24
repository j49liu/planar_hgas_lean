import PlanarHgas.IntegralTerms

/-! Regression checks for the executable construction of residue labels. -/
namespace PlanarHgas.ReverseTests
open DenseRat Subdivision

#guard (samples [2] 5).isEmpty
#guard (samples [0,-1,0,1] 4).length == 3
#guard residueList [1] [1,0,1] == [0,0,-1,0,4]
#guard (integralTerms [1] [0,1]).isEmpty
#guard (integralTerms [] [3]).isEmpty

-- For 1/(1+t²), the upper pole is i and the residue is -i/2.
#guard match integralTerms [1] [1,0,1] with
  | [(w,p,l,r)] => w == 1 && validLabel p l r && l < -1/2 && -1/2 < r &&
                     Sturm.value (asRat p) (-1/2) == 0
  | _ => false

end PlanarHgas.ReverseTests
