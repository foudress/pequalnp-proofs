import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67968

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [13, 1]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.and, [20, 10]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [23, 18]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩], 27⟩

end PEqualNP.Outside.L_meta_67968

open PEqualNP.Outside.L_meta_67968 in
theorem PEqualNP.Outside.L_meta_67968 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4635266451 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
