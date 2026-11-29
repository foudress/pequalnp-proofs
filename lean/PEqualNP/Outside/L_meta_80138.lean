import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80138

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [17, 4]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [21, 7]⟩,
    ⟨GateOp.or, [22, 8]⟩,
    ⟨GateOp.and, [2, 23]⟩,
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [25, 11]⟩,
    ⟨GateOp.and, [3, 13]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 26]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_80138

open PEqualNP.Outside.L_meta_80138 in
theorem PEqualNP.Outside.L_meta_80138 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33441873833 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
