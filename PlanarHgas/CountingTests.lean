import PlanarHgas.DClassification

/-! Regression cases for the three-level counting construction. -/
namespace PlanarHgas.CHR.Tests
open BitWords BitModel

#guard digitProduct 9 3 234 == 24
#guard digitProduct 9 3 214 == 0
#guard digitProduct 9 3 24 == 0
#guard Powers.test 4
#guard Powers.test 27
#guard Powers.test 4096
#guard !(Powers.test 12)
#guard !(Powers.test 127)

private def minusOne : Word := pack [
  pack [[false,false],natWord 0,natWord 0],
  pack [[false,true],natWord 0,natWord 1]]

#guard gateCount minusOne == 2
#guard outputOf minusOne == -1
#guard readMod (minusOne,7) == 6
#guard readMod ([],5) == 1
#guard readMod ([true],5) == 0

-- The primes up to 5 have product 30. At p = 5 the cofactor
-- reduces to 1. At p = 2 the inverse exponent is zero.
#guard term ((5,5),1,4,0) == 128
#guard term ((5,5),1,4,1) == 96
#guard term ((5,2),1,1,0) == 80
#guard term ((5,2),1,1,1) == 0

end PlanarHgas.CHR.Tests
