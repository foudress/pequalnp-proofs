import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79964

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [4, 12]⟩,
    ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [15, 5]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [18, 5]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.and, [13, 9]⟩,
    ⟨GateOp.and, [19, 10]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 11]⟩], 29⟩

end PEqualNP.Outside.L_meta_79964

open PEqualNP.Outside.L_meta_79964 in
theorem PEqualNP.Outside.L_meta_79964 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55495088998 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
