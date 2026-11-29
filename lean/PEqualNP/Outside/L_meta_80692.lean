import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80692

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.or, [20, 9]⟩,
    ⟨GateOp.and, [18, 21]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [3, 23]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [25, 26]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [17, 22]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 27]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80692

open PEqualNP.Outside.L_meta_80692 in
theorem PEqualNP.Outside.L_meta_80692 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46964243935 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
