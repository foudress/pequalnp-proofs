import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68442

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [24, 18]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_68442

open PEqualNP.Outside.L_meta_68442 in
theorem PEqualNP.Outside.L_meta_68442 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34497799877 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
