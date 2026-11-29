import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67036

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [17, 8]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.and, [3, 21]⟩,
    ⟨GateOp.or, [20, 7]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.or, [25, 9]⟩,
    ⟨GateOp.and, [5, 26]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_67036

open PEqualNP.Outside.L_meta_67036 in
theorem PEqualNP.Outside.L_meta_67036 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34022446439 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
