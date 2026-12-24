import PlanarHgas.BitReductions
import PlanarHgas.SelectDisk

/-! Executable regression tests. The theorems in the imported modules prove
correctness independently of the evaluator used for these checks. -/
namespace PlanarHgas.ReductionTests
open Sturm DenseRat BitWords Slp.Emit GasInput

-- (X - 1)² (X + 2) has two distinct roots.
#guard intervalCount [2,-3,0,1] (-3) 2 == 2
#guard intervalCount [2,-3,0,1] (-2) 1 == 0
#guard validLabel [2,-3,0,1] 0 2
#guard !validLabel [2,-3,0,1] 1 2
#guard !validLabel [0,0] (-1) 1
#guard !validLabel [1,0,1] (-1) 1
#guard !validLabel [2,-3,0,1] (-3) 2
#guard negativeAtRoots [] [-1,0,-1]
#guard !negativeAtRoots [] [0,0,-1]
#guard !negativeAtRoots [2,-3,0,1] [-1,1]
#guard negativeAtRoots [2,-3,0,1] [-2,1]
#guard rootFree [1,0,1,0]
#guard !rootFree []
#guard validPair [1] [1,0,2,0,1]
#guard !validPair [1] [1,-2,1]
#guard !validPair [0,1] [1,0,1]
#guard validPair [] [-1]
#guard !validPair [] []
#guard halveLabel [2,-3,0,1] 0 2 == (1/2,3/2)
#guard bisectLabel [-2,0,1] 1 2 4 == (11/8,23/16)
#guard let p := selectDisk [2,-3,0,1] 0 2; p.1 < 1 && 1 < p.2 && p.2 - p.1 < 1/4
#guard let p := selectDisk [-2,0,1] 1 2; p.1^2 < 2 && 2 < p.2^2 && p.2 - p.1 < 1/4

-- Fields with identically zero angular speed, a vertical invariant ray,
-- a rotation, and an even degree.
#guard GasInput.reduce (d := 1) ![-1,0] ![0,-1] == fixedPair true
#guard GasInput.reduce (d := 1) ![-1,0] ![0,1] == fixedPair false
#guard GasInput.reduce (d := 2) ![1,2,3] ![4,5,6] == fixedPair false
#guard !hasRay (d := 1) ![-1,-1] ![1,-1]
#guard !raysAttract (d := 1) ![-1,0] ![1,0]
#guard let p := GasInput.reduce (d := 1) ![-1,-1] ![1,-1]; validPair p.1 p.2
#guard let p := hermite [1] [1,0,2,0,1]; validPair p.1 p.2 && deg (asRat p.2) == 2 &&
    2 * value (asRat p.1) 0 == value (asRat p.2) 0

-- Malformed framing, a zero denominator, a split past the end, a
-- zero-degree field and a forward reference to register 1.
#guard (unpack [true]).isNone
#guard (readRat (intWord 1) (intWord 0)).isNone
#guard (readPair (pack [natWord 4,intWord 1])).isNone
#guard (readField (fieldBits ⟨0,![(1:ℚ)],![(2:ℚ)]⟩)).isNone
#guard (readProgram (pack [pack [[false,false],natWord 0,natWord 1]])).isNone
#guard integralToProgram [] == zeroProgram
#guard integralToProgram (pairBits ([1],[0,1])) == zeroProgram
#guard readPair (gasToIntegral []) == some (fixedPair false)
#guard readPair (pairBits ([-4,0],[0,0,1])) == some ([-4,0],[0,0,1])

end PlanarHgas.ReductionTests
