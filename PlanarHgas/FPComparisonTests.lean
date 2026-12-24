import PlanarHgas.FPSingularBits
import PlanarHgas.FPIntegerRoots
import PlanarHgas.IndexedRoots

/-! Regression tests for the root comparisons in Remark 7.7. -/

namespace PlanarHgas.ComparisonTests
open BitWords DenseRat

#guard IntegerRoots.convert (IntegerRoots.encode 0 [(1,-8,true,[false,false])]) ==
  algBits 0 [(1,[8,0,0,1],-9,0)]
#guard IntegerRoots.convert (IntegerRoots.encode 0 [(1,0,false,[])]) ==
  algBits 0 [(1,[0,1],-1,1)]
#guard IntegerRoots.convert [true] == algBits 0 []
#guard !checks [IntegerRoots.summand (1,-9,false,[false])]
#guard checks [IntegerRoots.summand (1,9,true,[true])]

private def weights (a : SingularComparison.Columns) : Option (ℚ × List ℚ) :=
  (readAlg (SingularComparison.convert (SingularComparison.encode (7/2) a))).map
    fun s => (s.1, s.2.map (·.1))

#guard weights [[1,0],[0,1]] == some (-7/2,[2])
#guard weights [[0,0],[0,0]] == some (-7/2,[])
#guard weights [[1,0],[0,2]] == some (-7/2,[1,1])
#guard weights [[3,4]] == some (-7/2,[1])
#guard weights [[1],[0,1]] == some (0,[])
#guard weights [] == some (-7/2,[])
#guard SingularComparison.convert [true] == algBits 0 []

-- The polynomial (X+1)^2 (X−2) has two distinct roots.
#guard IndexedRoots.compile (algBits 0 [(1,[-2,-3,0,1],1,3)]) ==
  (0,[(1,[-2,-3,0,1],2)])
#guard IndexedRoots.compile (algBits (-1) [(1,[-2,-3,0,1],2,3)]) == (0,[])
#guard IndexedRoots.compile [true] == (0,[])

end PlanarHgas.ComparisonTests
