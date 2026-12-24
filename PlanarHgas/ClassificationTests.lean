import PlanarHgas.WeakSquareRoot
import PlanarHgas.PPMachine

/-! Edge cases for the reductions and the succinct sign test. -/
namespace PlanarHgas.BitModel.Tests
open Slp Slp.Emit CHR BitWords

#guard (readProgram []).isSome
#guard (readProgram [true]).isNone
#guard (readProgram (pack [pack [[true,true],natWord 0,natWord 0]])).isNone
#guard (readProgram (pack [pack [[true,false],natWord 1,natWord 0]])).isNone
#guard (readProgram (pack [pack [[true,false],natWord 0,natWord 0]])).isSome

private def arithmetic : List RatGate :=
  [((false,false),0,0),((false,true),0,1),((true,false),1,2)]

#guard ModEval.run 5 arithmetic == [1,2,4,3]
#guard ModEval.run 1 arithmetic == [0,0,0,0]
#guard readEntry (arithmetic,address (cutoff 3) 0 0 5 2)
#guard !(readEntry (arithmetic,address (cutoff 3) 0 0 5 3))
#guard readEntry (arithmetic,address (cutoff 3) 2 11 7 1)
#guard !(readEntry (arithmetic,address (cutoff 3) 2 11 7 2))
#guard !(readEntry (arithmetic,0))
#guard PP.parse (true :: false :: PP.encode ([false,true],17)) == (([false,true],17),true,false)
#guard !ssrEqual [true]
#guard !ssrEqual (ssrBits 0 [(1,0)])
#guard ssrEqual (ssrBits 0 [])
#guard weakToStrict (ssrBits 0 []) == ssrBits (-1) []
#guard weakToStrict (ssrBits 1 []) == ssrBits 1 []

end PlanarHgas.BitModel.Tests
