import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69072

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.and, [18, 10]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [20, 3]⟩,
    ⟨GateOp.or, [21, 4]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [24, 17]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_69072

open PEqualNP.Outside.L_meta_69072 in
theorem PEqualNP.Outside.L_meta_69072 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52126155852 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
