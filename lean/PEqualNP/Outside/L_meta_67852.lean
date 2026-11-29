import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67852

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [19, 10]⟩,
    ⟨GateOp.and, [1, 20]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [22, 2]⟩,
    ⟨GateOp.and, [23, 6]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.and, [25, 9]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_67852

open PEqualNP.Outside.L_meta_67852 in
theorem PEqualNP.Outside.L_meta_67852 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15163145737 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
