import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67064

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [20, 3]⟩,
    ⟨GateOp.or, [21, 4]⟩,
    ⟨GateOp.and, [22, 6]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [1, 24]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [4, 26]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 25]⟩,
    ⟨GateOp.or, [31, 27]⟩,
    ⟨GateOp.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_67064

open PEqualNP.Outside.L_meta_67064 in
theorem PEqualNP.Outside.L_meta_67064 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29590283525 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
