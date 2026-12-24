import PlanarHgas.BitSsrSize

/-! Executable regression tests for ALGSUM and signed square-root inputs. -/

namespace PlanarHgas.BitWords.Tests

open DenseRat

private def signedLabels : List Summand :=
  [(3/2, [-2,0,1], 1, 2), (-2, [1,-2,1], 0, 2)]

#guard readAlg (algBits (-5/3) signedLabels) == some (-5/3, signedLabels)
#guard readAlg (pack [intWord 6, intWord (-4)]) == some (-3/2, [])
#guard (readAlg []).isNone
#guard (readAlg [true]).isNone
#guard (readAlg (pack [intWord 1])).isNone
#guard (readAlg (pack [intWord 1, intWord 0])).isNone
#guard (readAlg (pack [intWord 1, intWord 1, [true]])).isNone
#guard (readSummand (pack (ratBlocks [1,2]))).isNone
#guard (readSummand (pack (intWord 1 :: intWord 0 :: ratBlocks [1,2]))).isNone
#guard (readSummand (pack (ratBlocks [1,0,2] ++ [[]]))).isNone

-- The malformed block and the validly framed interval containing no root
-- both give a no-instance, even when the offset is strictly negative.
#guard readPair (algToIntegral [true]) == some (GasInput.fixedPair false)
#guard readPair (algToIntegral (algBits (-1) [(1,[1,0,1],-1,1)])) == some ([0], [1,0,1])
#guard readPair (algToIntegral (algBits (-3/2) [])) == some ([3], [2,0,2])
#guard readPair (algToIntegral (algBits 0 [])) == some ([0], [1,0,1])

-- The second label has a repeated root, which contributes only once.
#guard let p := readPair (algToIntegral (algBits (-5/3) signedLabels))
       p.any (fun q => validPair q.1 q.2 && deg (asRat q.2) == 16)

private def signedRadicals : List SsrTerm := [(-2,2), (3,9), (0,1)]

#guard readSsr (ssrBits (-4) signedRadicals) == some (-4, signedRadicals)
#guard readAlg (ssrToAlg (ssrBits (-4) signedRadicals)) ==
    some (-4, [(-2,[-2,0,1],0,3), (3,[-9,0,1],0,10), (0,[-1,0,1],0,2)])
#guard readAlg (ssrToAlg (ssrBits (-4) [])) == some (-4, [])
#guard (readSsr [true]).isNone
#guard (readSsr (pack [intWord 0, intWord 2])).isNone
#guard (readSsr (pack [intWord 0, [], intWord 3])).isNone
#guard ssrToAlg [] == algBits 0 []
#guard ssrToAlg (ssrBits (-1) [(0,0)]) == algBits 0 []
#guard ssrToAlg (ssrBits (-1) [(3,-2)]) == algBits 0 []
#guard let w := ssrBits (-4) signedRadicals
       (ssrToAlg w).length ≤ 13 * w.length

end PlanarHgas.BitWords.Tests
