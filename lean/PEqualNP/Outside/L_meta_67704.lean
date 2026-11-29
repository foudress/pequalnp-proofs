import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67704

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [18, 4]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.or, [16, 0]⟩,
    ⟨GateOp.or, [21, 5]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [24, 17]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_67704

open PEqualNP.Outside.L_meta_67704 in
theorem PEqualNP.Outside.L_meta_67704 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43697832625 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
