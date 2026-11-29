import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74053

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [17, 7]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_74053

open PEqualNP.Outside.L_meta_74053 in
theorem PEqualNP.Outside.L_meta_74053 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26953191 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
