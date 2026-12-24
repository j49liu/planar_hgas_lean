import PlanarHgas.BitStability

/-! Executable equality and weak-inequality regression tests. -/
namespace PlanarHgas.BitWords.Tests

#guard !algZero []
#guard algZero (algBits 0 [])
#guard !algZero (algBits 1 [])
#guard !algZero (algBits 0 [(0,[1,0,1],-1,1)])
#guard algZero (algBits (-1) [(1,[1,-2,1],0,2)])
#guard !algZero (algBits 0 [(1,[-2,0,1],1,2)])
-- The two distinct polynomials select roots related by a factor of two.
#guard algZero (algBits 0 [(2,[-2,0,1],1,2),(-1,[-8,0,1],2,3)])

#guard !decideCentre []
#guard !decideCentre (fieldBits ⟨1,![-1,0],![0,-1]⟩)
#guard decideCentre (fieldBits ⟨1,![0,-1],![1,0]⟩)
#guard hlsToAlg (fieldBits ⟨1,![-1,0],![0,-1]⟩) == algBits (-1) []
#guard hlsToAlg (fieldBits ⟨1,![1,0],![0,1]⟩) == algBits 0 []
#guard algToHls (algBits 0 []) == unstable
#guard algToHls (algBits (-1) []) == algToGas (algBits (-1) [])
#guard algToHls (algBits (-1) [(1,[1,0,1],-1,1)]) == unstable

end PlanarHgas.BitWords.Tests
