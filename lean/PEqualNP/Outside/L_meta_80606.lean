import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80606

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [9, 13]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [18, 11]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.and, [5, 19]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [24, 22]⟩,
    ⟨GateOp.or, [25, 3]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_80606

open PEqualNP.Outside.L_meta_80606 in
theorem PEqualNP.Outside.L_meta_80606 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39745021945 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
