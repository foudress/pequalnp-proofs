import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80668

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.and, [3, 13]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [19, 8]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [22, 7]⟩,
    ⟨GateOp.or, [23, 10]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.or, [26, 2]⟩,
    ⟨GateOp.or, [27, 18]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_80668

open PEqualNP.Outside.L_meta_80668 in
theorem PEqualNP.Outside.L_meta_80668 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59302474940 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
