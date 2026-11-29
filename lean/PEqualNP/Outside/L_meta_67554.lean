import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67554

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [21, 8]⟩,
    ⟨GateOp.and, [3, 22]⟩,
    ⟨GateOp.or, [21, 10]⟩,
    ⟨GateOp.or, [24, 11]⟩,
    ⟨GateOp.and, [4, 25]⟩,
    ⟨GateOp.and, [5, 9]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 26]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_67554

open PEqualNP.Outside.L_meta_67554 in
theorem PEqualNP.Outside.L_meta_67554 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9566867956 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
