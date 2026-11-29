import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70145

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.and, [15, 11]⟩,
    ⟨GateOp.or, [17, 14]⟩,
    ⟨GateOp.and, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70145

open PEqualNP.Outside.L_meta_70145 in
theorem PEqualNP.Outside.L_meta_70145 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790119 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
