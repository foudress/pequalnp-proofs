import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70075

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [15, 13]⟩,
    ⟨GateOp.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70075

open PEqualNP.Outside.L_meta_70075 in
theorem PEqualNP.Outside.L_meta_70075 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739363 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
