import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81032

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.or, [18, 11]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [22, 9]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [5, 25]⟩,
    ⟨GateOp.or, [15, 16]⟩,
    ⟨GateOp.or, [27, 19]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_81032

open PEqualNP.Outside.L_meta_81032 in
theorem PEqualNP.Outside.L_meta_81032 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11172692135 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
