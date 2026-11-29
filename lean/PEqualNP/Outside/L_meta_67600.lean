import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67600

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [21, 3]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.or, [21, 2]⟩,
    ⟨GateOp.and, [25, 10]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_67600

open PEqualNP.Outside.L_meta_67600 in
theorem PEqualNP.Outside.L_meta_67600 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 984964807 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
