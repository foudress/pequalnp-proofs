import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70134

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [10, 7]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [2, 13]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.and, [14, 11]⟩,
    ⟨GateOp.or, [12, 17]⟩,
    ⟨GateOp.and, [16, 15]⟩,
    ⟨GateOp.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70134

open PEqualNP.Outside.L_meta_70134 in
theorem PEqualNP.Outside.L_meta_70134 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789092 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
