import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67532

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.or, [18, 11]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.and, [4, 10]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [23, 19]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_67532

open PEqualNP.Outside.L_meta_67532 in
theorem PEqualNP.Outside.L_meta_67532 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 281618028 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
