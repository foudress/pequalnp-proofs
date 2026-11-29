import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67066

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [17, 7]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [20, 2]⟩,
    ⟨GateOp.or, [21, 3]⟩,
    ⟨GateOp.and, [22, 9]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [4, 24]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 26]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_67066

open PEqualNP.Outside.L_meta_67066 in
theorem PEqualNP.Outside.L_meta_67066 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7938485736 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
