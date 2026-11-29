import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67380

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.and, [5, 9]⟩,
    ⟨GateOp.or, [16, 0]⟩,
    ⟨GateOp.and, [20, 10]⟩,
    ⟨GateOp.or, [15, 1]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [24, 18]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_67380

open PEqualNP.Outside.L_meta_67380 in
theorem PEqualNP.Outside.L_meta_67380 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64497338514 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
