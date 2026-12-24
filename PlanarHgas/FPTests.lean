import PlanarHgas.FPEmitCompile
import PlanarHgas.FPForward
import PlanarHgas.FPEmitNumbers

/-! Executable checks for the costed representations. -/
namespace PlanarHgas.BitModel.Tests
open Slp BitWords

private def circuit : Circuit 4 :=
  ((((Circuit.one.step .add 0 0).step .sub 1 0).step .mul 1 2).step .div 3 1)

#guard ratListing circuit ==
  [((false,false),0,0),((false,true),1,0),((true,false),1,2),((true,true),3,1)]
#guard (Compiler.run (ratListing circuit)).2 == [(0,0),(3,4),(7,8),(9,10),(11,12)]
#guard compileWords (ratListing circuit,List.replicate 3 (),-1) ==
  Emit.programBits (Emit.compiledQuery circuit 3 (-1)).2
#guard compileWords ([],[],1) == Emit.programBits (Emit.compiledQuery .one 0 1).2
#guard (Compiler.run [((false,true),1024,17)]).1 ==
  (Compiler.run [((false,true),0,0)]).1
#guard (emitNumbers ([1,0,1],[-1])).1.length == 2
#guard (readField (pack [natWord (2^128)])).isNone
#guard readPair (gasToIntegral (pack [natWord (2^128)])) == some (GasInput.fixedPair false)

end PlanarHgas.BitModel.Tests
