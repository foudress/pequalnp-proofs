import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72332

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [17, 7]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [1, 20]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_72332

open PEqualNP.Outside.L_meta_72332 in
theorem PEqualNP.Outside.L_meta_72332 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661603 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
