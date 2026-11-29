import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70365

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.or, [15, 5]⟩,
    ⟨GateOp.or, [17, 8]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [20, 16]⟩,
    ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_70365

open PEqualNP.Outside.L_meta_70365 in
theorem PEqualNP.Outside.L_meta_70365 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15930467 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
