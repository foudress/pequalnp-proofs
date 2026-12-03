import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133932

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.and, [4, 15]⟩,
    ⟨GateOp.or, [16, 17]⟩,
    ⟨GateOp.or, [20, 18]⟩,
    ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_133932

open PEqualNP.Outside.L_meta_133932 in
theorem PEqualNP.Outside.L_meta_133932 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494791 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
