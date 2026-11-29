import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69947

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [13, 12]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.and, [14, 10]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_69947

open PEqualNP.Outside.L_meta_69947 in
theorem PEqualNP.Outside.L_meta_69947 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9638019 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
