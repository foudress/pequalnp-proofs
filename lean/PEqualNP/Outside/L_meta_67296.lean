import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67296

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.or, [16, 9]⟩,
    ⟨GateOp.and, [13, 17]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [21, 9]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [24, 10]⟩,
    ⟨GateOp.and, [5, 25]⟩,
    ⟨GateOp.or, [12, 18]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_67296

open PEqualNP.Outside.L_meta_67296 in
theorem PEqualNP.Outside.L_meta_67296 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56529647556 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
