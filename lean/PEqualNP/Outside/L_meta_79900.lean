import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79900

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.and, [4, 13]⟩,
    ⟨GateOp.and, [5, 16]⟩,
    ⟨GateOp.or, [17, 1]⟩,
    ⟨GateOp.or, [21, 18]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_79900

open PEqualNP.Outside.L_meta_79900 in
theorem PEqualNP.Outside.L_meta_79900 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14319357919 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
