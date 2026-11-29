import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68984

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [17, 7]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.or, [19, 9]⟩,
    ⟨GateOp.and, [2, 20]⟩,
    ⟨GateOp.or, [17, 8]⟩,
    ⟨GateOp.or, [22, 10]⟩,
    ⟨GateOp.and, [3, 23]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [4, 25]⟩,
    ⟨GateOp.or, [12, 16]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_68984

open PEqualNP.Outside.L_meta_68984 in
theorem PEqualNP.Outside.L_meta_68984 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23787402632 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
