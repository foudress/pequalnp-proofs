import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67430

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.or, [18, 2]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [22, 2]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [6, 14]⟩,
    ⟨GateOp.or, [25, 17]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_67430

open PEqualNP.Outside.L_meta_67430 in
theorem PEqualNP.Outside.L_meta_67430 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50688071393 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
