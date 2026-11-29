import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70079

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.and, [2, 12]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_70079

open PEqualNP.Outside.L_meta_70079 in
theorem PEqualNP.Outside.L_meta_70079 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739456 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
