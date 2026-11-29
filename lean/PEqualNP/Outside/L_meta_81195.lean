import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81195

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [4, 12]⟩,
    ⟨GateOp.or, [1, 13]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [15, 5]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.and, [13, 9]⟩,
    ⟨GateOp.and, [2, 10]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.or, [22, 8]⟩,
    ⟨GateOp.or, [23, 19]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩], 26⟩

end PEqualNP.Outside.L_meta_81195

open PEqualNP.Outside.L_meta_81195 in
theorem PEqualNP.Outside.L_meta_81195 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6661853679 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
