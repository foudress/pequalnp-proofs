import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67932

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [23, 10]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.or, [16, 18]⟩,
    ⟨GateOp.or, [26, 19]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_67932

open PEqualNP.Outside.L_meta_67932 in
theorem PEqualNP.Outside.L_meta_67932 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54488072891 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
