import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68562

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [23, 6]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_68562

open PEqualNP.Outside.L_meta_68562 in
theorem PEqualNP.Outside.L_meta_68562 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32562648812 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
