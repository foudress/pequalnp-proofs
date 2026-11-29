import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67276

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [4, 12]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [14, 1]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.and, [16, 9]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.or, [18, 4]⟩,
    ⟨GateOp.and, [19, 10]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [21, 2]⟩,
    ⟨GateOp.or, [22, 3]⟩,
    ⟨GateOp.or, [23, 4]⟩,
    ⟨GateOp.and, [24, 11]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_67276

open PEqualNP.Outside.L_meta_67276 in
theorem PEqualNP.Outside.L_meta_67276 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61161540120 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
