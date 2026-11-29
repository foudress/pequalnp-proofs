import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67328

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.and, [3, 21]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [23, 9]⟩,
    ⟨GateOp.or, [24, 10]⟩,
    ⟨GateOp.and, [4, 25]⟩,
    ⟨GateOp.or, [23, 7]⟩,
    ⟨GateOp.or, [27, 10]⟩,
    ⟨GateOp.and, [5, 28]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [30, 20]⟩,
    ⟨GateOp.or, [31, 22]⟩,
    ⟨GateOp.or, [32, 26]⟩,
    ⟨GateOp.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_67328

open PEqualNP.Outside.L_meta_67328 in
theorem PEqualNP.Outside.L_meta_67328 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58993800803 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
