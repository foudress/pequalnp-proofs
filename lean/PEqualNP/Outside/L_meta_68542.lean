import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68542

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [19, 8]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.and, [18, 21]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [24, 8]⟩,
    ⟨GateOp.and, [23, 25]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [28, 10]⟩,
    ⟨GateOp.and, [27, 29]⟩,
    ⟨GateOp.or, [17, 22]⟩,
    ⟨GateOp.or, [31, 26]⟩,
    ⟨GateOp.or, [32, 30]⟩], 33⟩

end PEqualNP.Outside.L_meta_68542

open PEqualNP.Outside.L_meta_68542 in
theorem PEqualNP.Outside.L_meta_68542 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64411635103 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
