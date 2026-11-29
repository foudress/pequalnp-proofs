import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76402

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [0, 16]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.and, [4, 13]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_76402

open PEqualNP.Outside.L_meta_76402 in
theorem PEqualNP.Outside.L_meta_76402 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40282295109 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
