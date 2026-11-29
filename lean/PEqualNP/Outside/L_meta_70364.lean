import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70364

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [11, 2]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.and, [13, 5]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.or, [16, 17]⟩,
    ⟨GateOp.or, [20, 18]⟩,
    ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_70364

open PEqualNP.Outside.L_meta_70364 in
theorem PEqualNP.Outside.L_meta_70364 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15930465 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
