import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67648

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [14, 1]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [17, 4]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [21, 2]⟩,
    ⟨GateOp.and, [22, 10]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [24, 4]⟩,
    ⟨GateOp.and, [25, 11]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [27, 18]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_67648

open PEqualNP.Outside.L_meta_67648 in
theorem PEqualNP.Outside.L_meta_67648 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51413897374 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
