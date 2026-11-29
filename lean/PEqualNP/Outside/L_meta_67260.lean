import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67260

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [13, 8]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.and, [15, 9]⟩,
    ⟨GateOp.or, [15, 5]⟩,
    ⟨GateOp.and, [17, 10]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [19, 2]⟩,
    ⟨GateOp.and, [20, 11]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [22, 16]⟩,
    ⟨GateOp.or, [23, 18]⟩,
    ⟨GateOp.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_67260

open PEqualNP.Outside.L_meta_67260 in
theorem PEqualNP.Outside.L_meta_67260 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51580733216 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
