import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70137

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.or, [17, 11]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.and, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_70137

open PEqualNP.Outside.L_meta_70137 in
theorem PEqualNP.Outside.L_meta_70137 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789127 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
