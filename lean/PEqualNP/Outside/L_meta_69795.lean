import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69795

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [10, 3]⟩,
    ⟨GateOp.and, [11, 5]⟩,
    ⟨GateOp.or, [10, 0]⟩,
    ⟨GateOp.or, [13, 1]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [18, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_69795

open PEqualNP.Outside.L_meta_69795 in
theorem PEqualNP.Outside.L_meta_69795 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7507010 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
