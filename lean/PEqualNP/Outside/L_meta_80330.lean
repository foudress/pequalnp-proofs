import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80330

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.or, [15, 0]⟩,
    ⟨GateOp.or, [17, 1]⟩,
    ⟨GateOp.and, [18, 9]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.or, [20, 5]⟩,
    ⟨GateOp.and, [21, 10]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [25, 16]⟩,
    ⟨GateOp.or, [26, 19]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_80330

open PEqualNP.Outside.L_meta_80330 in
theorem PEqualNP.Outside.L_meta_80330 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17695885977 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
