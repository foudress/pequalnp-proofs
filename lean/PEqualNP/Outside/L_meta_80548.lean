import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80548

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [17, 8]⟩,
    ⟨GateOp.and, [1, 18]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [20, 9]⟩,
    ⟨GateOp.and, [2, 21]⟩,
    ⟨GateOp.or, [21, 6]⟩,
    ⟨GateOp.or, [23, 7]⟩,
    ⟨GateOp.and, [3, 24]⟩,
    ⟨GateOp.and, [4, 13]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [5, 27]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [29, 22]⟩,
    ⟨GateOp.or, [30, 25]⟩,
    ⟨GateOp.or, [31, 26]⟩,
    ⟨GateOp.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_80548

open PEqualNP.Outside.L_meta_80548 in
theorem PEqualNP.Outside.L_meta_80548 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27174815135 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
