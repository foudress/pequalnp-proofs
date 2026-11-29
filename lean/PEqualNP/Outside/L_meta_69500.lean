import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69500

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.or, [17, 0]⟩,
    ⟨GateOp.and, [21, 10]⟩,
    ⟨GateOp.or, [16, 18]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_69500

open PEqualNP.Outside.L_meta_69500 in
theorem PEqualNP.Outside.L_meta_69500 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14114468436 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
