import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67316

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_67316

open PEqualNP.Outside.L_meta_67316 in
theorem PEqualNP.Outside.L_meta_67316 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4106408566 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
