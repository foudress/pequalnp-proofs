import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67074

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.and, [18, 9]⟩,
    ⟨GateOp.or, [18, 0]⟩,
    ⟨GateOp.and, [20, 10]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [22, 1]⟩,
    ⟨GateOp.or, [23, 2]⟩,
    ⟨GateOp.and, [24, 11]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [26, 17]⟩,
    ⟨GateOp.or, [27, 19]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_67074

open PEqualNP.Outside.L_meta_67074 in
theorem PEqualNP.Outside.L_meta_67074 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31557400624 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
