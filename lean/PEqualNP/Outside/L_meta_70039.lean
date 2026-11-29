import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70039

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.and, [11, 15]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.and, [12, 17]⟩,
    ⟨GateOp.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70039

open PEqualNP.Outside.L_meta_70039 in
theorem PEqualNP.Outside.L_meta_70039 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706561 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
