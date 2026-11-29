import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68546

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [15, 1]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.and, [20, 9]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [22, 2]⟩,
    ⟨GateOp.and, [23, 10]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [26, 19]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_68546

open PEqualNP.Outside.L_meta_68546 in
theorem PEqualNP.Outside.L_meta_68546 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1321587134 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
