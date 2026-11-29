import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68836

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [16, 8]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [15, 18]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [20, 8]⟩,
    ⟨GateOp.or, [21, 9]⟩,
    ⟨GateOp.and, [3, 22]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [4, 24]⟩,
    ⟨GateOp.or, [24, 8]⟩,
    ⟨GateOp.and, [5, 26]⟩,
    ⟨GateOp.or, [14, 19]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_68836

open PEqualNP.Outside.L_meta_68836 in
theorem PEqualNP.Outside.L_meta_68836 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47923817905 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
