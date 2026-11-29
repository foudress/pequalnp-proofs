import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67462

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [24, 17]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_67462

open PEqualNP.Outside.L_meta_67462 in
theorem PEqualNP.Outside.L_meta_67462 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56272492052 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
