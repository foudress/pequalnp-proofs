import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68468

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.or, [20, 9]⟩,
    ⟨GateOp.and, [5, 21]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [2, 10]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_68468

open PEqualNP.Outside.L_meta_68468 in
theorem PEqualNP.Outside.L_meta_68468 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29766043778 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
