import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70140

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [14, 11]⟩,
    ⟨GateOp.and, [16, 12]⟩,
    ⟨GateOp.or, [18, 15]⟩,
    ⟨GateOp.and, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70140

open PEqualNP.Outside.L_meta_70140 in
theorem PEqualNP.Outside.L_meta_70140 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790114 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
