import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67320

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.or, [19, 10]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.or, [19, 6]⟩,
    ⟨GateOp.or, [22, 7]⟩,
    ⟨GateOp.and, [5, 23]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [25, 14]⟩,
    ⟨GateOp.or, [26, 17]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_67320

open PEqualNP.Outside.L_meta_67320 in
theorem PEqualNP.Outside.L_meta_67320 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51483280388 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
