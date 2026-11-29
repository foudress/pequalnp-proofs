import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70170

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [13, 1]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.and, [15, 6]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.or, [12, 16]⟩,
    ⟨GateOp.or, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_70170

open PEqualNP.Outside.L_meta_70170 in
theorem PEqualNP.Outside.L_meta_70170 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768898 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
