import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67758

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.or, [22, 11]⟩,
    ⟨GateOp.and, [5, 23]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [25, 18]⟩,
    ⟨GateOp.or, [26, 19]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_67758

open PEqualNP.Outside.L_meta_67758 in
theorem PEqualNP.Outside.L_meta_67758 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59865470177 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
