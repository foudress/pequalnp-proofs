import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72903

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.and, [2, 14]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [16, 6]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [21, 18]⟩,
    ⟨GateOp.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_72903

open PEqualNP.Outside.L_meta_72903 in
theorem PEqualNP.Outside.L_meta_72903 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609901 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
