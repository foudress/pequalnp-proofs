import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72424

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [2, 14]⟩,
    ⟨GateOp.or, [14, 5]⟩,
    ⟨GateOp.or, [16, 8]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.or, [16, 9]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [21, 15]⟩,
    ⟨GateOp.or, [22, 18]⟩,
    ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_72424

open PEqualNP.Outside.L_meta_72424 in
theorem PEqualNP.Outside.L_meta_72424 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24615075 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
