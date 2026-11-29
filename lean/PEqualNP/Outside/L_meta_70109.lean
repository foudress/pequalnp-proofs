import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70109

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [14, 11]⟩,
    ⟨GateOp.or, [1, 11]⟩,
    ⟨GateOp.or, [16, 12]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.and, [18, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_70109

open PEqualNP.Outside.L_meta_70109 in
theorem PEqualNP.Outside.L_meta_70109 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787872 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
