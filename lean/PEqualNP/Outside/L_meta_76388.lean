import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76388

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [23, 21]⟩,
    ⟨GateOp.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_76388

open PEqualNP.Outside.L_meta_76388 in
theorem PEqualNP.Outside.L_meta_76388 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48550118696 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
