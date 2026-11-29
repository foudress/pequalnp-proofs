import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73749

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [21, 17]⟩,
    ⟨GateOp.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_73749

open PEqualNP.Outside.L_meta_73749 in
theorem PEqualNP.Outside.L_meta_73749 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624485 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
