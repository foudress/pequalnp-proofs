import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67740

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [20, 10]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [15, 16]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_67740

open PEqualNP.Outside.L_meta_67740 in
theorem PEqualNP.Outside.L_meta_67740 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48479355961 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
