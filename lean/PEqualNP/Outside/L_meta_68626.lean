import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68626

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [13, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [15, 12]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.or, [23, 21]⟩,
    ⟨GateOp.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_68626

open PEqualNP.Outside.L_meta_68626 in
theorem PEqualNP.Outside.L_meta_68626 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42620582368 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
