import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80434

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [16, 8]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.or, [19, 11]⟩,
    ⟨GateOp.and, [2, 20]⟩,
    ⟨GateOp.or, [16, 6]⟩,
    ⟨GateOp.and, [3, 22]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [24, 8]⟩,
    ⟨GateOp.and, [4, 25]⟩,
    ⟨GateOp.or, [22, 11]⟩,
    ⟨GateOp.and, [5, 27]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [29, 21]⟩,
    ⟨GateOp.or, [30, 23]⟩,
    ⟨GateOp.or, [31, 26]⟩,
    ⟨GateOp.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_80434

open PEqualNP.Outside.L_meta_80434 in
theorem PEqualNP.Outside.L_meta_80434 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46526342061 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
