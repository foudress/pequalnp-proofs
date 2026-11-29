import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74015

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.or, [7, 12]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.and, [3, 14]⟩,
    ⟨GateOp.and, [4, 15]⟩,
    ⟨GateOp.or, [16, 17]⟩,
    ⟨GateOp.or, [21, 18]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_74015

open PEqualNP.Outside.L_meta_74015 in
theorem PEqualNP.Outside.L_meta_74015 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25939435 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
