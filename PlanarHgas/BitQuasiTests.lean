import PlanarHgas.BitQuasiSize

/-! Executable examples of the binary weighted tests and reductions. -/
namespace PlanarHgas.BitWords
open Quasi.Input

#guard (readQuasi []).isNone
#guard (readQuasi [true]).isNone
#guard (readQuasi (quasiBits ⟨0,1,0,[],[]⟩)).isNone
#guard (readQuasi (quasiBits ⟨2,2,0,[-1],[-1]⟩)).isNone
#guard (readQuasi (quasiBits ⟨1,2,1,[1],[0,1]⟩)).isNone
#guard (readQuasi (quasiBits ⟨1,2,1,[1,1],[0,1,0]⟩)).isNone
#guard (readQuasi (pack [natWord 1,natWord 2,natWord 0,intWord 1,intWord 0])).isNone
#guard quasiToGas [true] == answerField false

-- The two nilpotent fields from the manuscript.
private def centreExample : Data := ⟨1,2,1,[-1,1],[0,1]⟩
private def gasExample : Data := ⟨1,3,2,[1,0],[-1,-1]⟩
#guard centreExample.rotates && gasExample.rotates
#guard !evenQuasi (quasiBits centreExample)
#guard quasiToGas (quasiBits centreExample) == answerField false
#guard quasiToGas (quasiBits gasExample) ==
  fieldBits ⟨1, ![0,3], ![-1,-1]⟩

-- A non-rotating field with axis equilibria, then two with K identically zero.
#guard evenQuasi (quasiBits ⟨1,2,0,[-1/3],[-1,0]⟩)
#guard evenQuasi (quasiBits ⟨1,2,0,[-1],[-2,0]⟩)
#guard !evenQuasi (quasiBits ⟨1,2,0,[0],[0,0]⟩)

-- No expansion to an array of length q or a loop to exponent 2*q.
#guard let q := 2^100
       evenQuasi (quasiBits ⟨1,q,0,[-1],[-(q:ℚ),0]⟩)

-- Round trip through odd weights, with exact division by both weights.
#guard let g : FieldData := ⟨1,![-1/2,-1],![1,-1/2]⟩
       quasiToGas (gasToType 3 5 (fieldBits g)) == fieldBits g
#guard let g : FieldData := ⟨1,![1,0],![0,1]⟩
       gasToQuasi (fieldBits g) == quasiBits ⟨1,1,0,[0,1],[1,0]⟩

end PlanarHgas.BitWords
