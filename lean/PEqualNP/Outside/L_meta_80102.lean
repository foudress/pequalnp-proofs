import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80102

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [14, 11]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [21, 3]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [23, 8]⟩,
    ⟨GateOp.and, [22, 24]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [17, 20]⟩,
    ⟨GateOp.or, [27, 25]⟩,
    ⟨GateOp.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_80102

open PEqualNP.Outside.L_meta_80102 in
theorem PEqualNP.Outside.L_meta_80102 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53141788059 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
