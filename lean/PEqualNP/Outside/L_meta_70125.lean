import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70125

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.and, [14, 11]⟩,
    ⟨GateOp.or, [16, 13]⟩,
    ⟨GateOp.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70125

open PEqualNP.Outside.L_meta_70125 in
theorem PEqualNP.Outside.L_meta_70125 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788064 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
