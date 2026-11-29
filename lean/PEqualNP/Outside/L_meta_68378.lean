import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68378

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.and, [18, 7]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.and, [22, 9]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [25, 2]⟩,
    ⟨GateOp.and, [26, 11]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 24]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_68378

open PEqualNP.Outside.L_meta_68378 in
theorem PEqualNP.Outside.L_meta_68378 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14004434669 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
