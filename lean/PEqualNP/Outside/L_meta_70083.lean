import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70083

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [18, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_70083

open PEqualNP.Outside.L_meta_70083 in
theorem PEqualNP.Outside.L_meta_70083 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739462 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
