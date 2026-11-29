import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81146

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [20, 8]⟩,
    ⟨GateOp.and, [19, 21]⟩,
    ⟨GateOp.and, [5, 14]⟩,
    ⟨GateOp.or, [12, 17]⟩,
    ⟨GateOp.or, [24, 18]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_81146

open PEqualNP.Outside.L_meta_81146 in
theorem PEqualNP.Outside.L_meta_81146 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40103333698 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
