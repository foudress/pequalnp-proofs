import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70002

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_70002

open PEqualNP.Outside.L_meta_70002 in
theorem PEqualNP.Outside.L_meta_70002 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672803 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
