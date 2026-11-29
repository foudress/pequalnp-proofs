import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72771

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [16, 6]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [21, 17]⟩,
    ⟨GateOp.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_72771

open PEqualNP.Outside.L_meta_72771 in
theorem PEqualNP.Outside.L_meta_72771 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563405 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
