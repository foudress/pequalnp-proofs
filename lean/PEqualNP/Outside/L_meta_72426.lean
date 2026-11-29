import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72426

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [3, 12]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [11, 14]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_72426

open PEqualNP.Outside.L_meta_72426 in
theorem PEqualNP.Outside.L_meta_72426 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24615969 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
