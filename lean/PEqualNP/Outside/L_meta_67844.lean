import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67844

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [4, 12]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.and, [15, 17]⟩,
    ⟨GateOp.and, [13, 9]⟩,
    ⟨GateOp.and, [16, 11]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [22, 8]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_67844

open PEqualNP.Outside.L_meta_67844 in
theorem PEqualNP.Outside.L_meta_67844 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38744487934 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
