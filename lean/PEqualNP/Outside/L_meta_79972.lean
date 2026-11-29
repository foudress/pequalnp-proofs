import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79972

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [18, 11]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [21, 9]⟩,
    ⟨GateOp.or, [22, 10]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.and, [5, 14]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [26, 17]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_79972

open PEqualNP.Outside.L_meta_79972 in
theorem PEqualNP.Outside.L_meta_79972 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21422796927 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
