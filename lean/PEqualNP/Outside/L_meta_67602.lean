import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67602

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.or, [22, 8]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_67602

open PEqualNP.Outside.L_meta_67602 in
theorem PEqualNP.Outside.L_meta_67602 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5087861853 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
