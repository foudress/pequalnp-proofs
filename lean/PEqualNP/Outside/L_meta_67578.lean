import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67578

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_67578

open PEqualNP.Outside.L_meta_67578 in
theorem PEqualNP.Outside.L_meta_67578 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18394209065 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
