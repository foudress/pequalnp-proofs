import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79978

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [22, 8]⟩,
    ⟨GateOp.and, [21, 23]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.and, [25, 6]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 26]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_79978

open PEqualNP.Outside.L_meta_79978 in
theorem PEqualNP.Outside.L_meta_79978 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57624423822 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
