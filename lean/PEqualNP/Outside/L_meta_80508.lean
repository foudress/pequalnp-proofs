import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80508

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.and, [22, 6]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_80508

open PEqualNP.Outside.L_meta_80508 in
theorem PEqualNP.Outside.L_meta_80508 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22805300082 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
