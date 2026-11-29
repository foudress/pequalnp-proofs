import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80794

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.and, [16, 2]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.or, [21, 18]⟩,
    ⟨GateOp.and, [17, 9]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [24, 23]⟩], 25⟩

end PEqualNP.Outside.L_meta_80794

open PEqualNP.Outside.L_meta_80794 in
theorem PEqualNP.Outside.L_meta_80794 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20811843024 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
