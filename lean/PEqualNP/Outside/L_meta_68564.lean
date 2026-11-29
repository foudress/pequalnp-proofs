import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68564

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.and, [16, 9]⟩,
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [18, 10]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [20, 17]⟩,
    ⟨GateOp.or, [21, 19]⟩,
    ⟨GateOp.or, [22, 11]⟩], 23⟩

end PEqualNP.Outside.L_meta_68564

open PEqualNP.Outside.L_meta_68564 in
theorem PEqualNP.Outside.L_meta_68564 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37206002744 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
