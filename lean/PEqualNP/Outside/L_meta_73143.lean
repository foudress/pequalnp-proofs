import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73143

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [21, 19]⟩,
    ⟨GateOp.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_73143

open PEqualNP.Outside.L_meta_73143 in
theorem PEqualNP.Outside.L_meta_73143 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24619305 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
