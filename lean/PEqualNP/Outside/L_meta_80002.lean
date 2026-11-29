import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80002

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [15, 12]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [6, 13]⟩,
    ⟨GateOp.or, [7, 12]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.and, [5, 19]⟩,
    ⟨GateOp.or, [0, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_80002

open PEqualNP.Outside.L_meta_80002 in
theorem PEqualNP.Outside.L_meta_80002 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53878702527 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
