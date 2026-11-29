import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66476

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 3]⟩,
    ⟨GateOp.or, [9, 4]⟩,
    ⟨GateOp.or, [13, 0]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.and, [7, 12]⟩,
    ⟨GateOp.or, [14, 6]⟩,
    ⟨GateOp.and, [12, 17]⟩,
    ⟨GateOp.or, [18, 5]⟩,
    ⟨GateOp.and, [15, 19]⟩,
    ⟨GateOp.and, [21, 16]⟩,
    ⟨GateOp.or, [22, 23]⟩,
    ⟨GateOp.or, [20, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_66476

open PEqualNP.Outside.L_meta_66476 in
theorem PEqualNP.Outside.L_meta_66476 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4033515536 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
