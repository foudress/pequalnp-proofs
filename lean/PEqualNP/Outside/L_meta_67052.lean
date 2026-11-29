import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67052

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [17, 9]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [19, 3]⟩,
    ⟨GateOp.and, [20, 10]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.or, [22, 5]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [25, 16]⟩,
    ⟨GateOp.or, [26, 18]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_67052

open PEqualNP.Outside.L_meta_67052 in
theorem PEqualNP.Outside.L_meta_67052 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35280460104 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
