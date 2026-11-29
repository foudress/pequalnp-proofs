import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69094

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [1, 12]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.or, [16, 5]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.and, [14, 8]⟩,
    ⟨GateOp.and, [17, 9]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 11]⟩], 27⟩

end PEqualNP.Outside.L_meta_69094

open PEqualNP.Outside.L_meta_69094 in
theorem PEqualNP.Outside.L_meta_69094 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60811008809 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
