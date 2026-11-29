import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70115

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [0, 11]⟩,
    ⟨GateOp.and, [10, 7]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.and, [14, 11]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [14, 12]⟩,
    ⟨GateOp.and, [18, 15]⟩,
    ⟨GateOp.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70115

open PEqualNP.Outside.L_meta_70115 in
theorem PEqualNP.Outside.L_meta_70115 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787969 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
