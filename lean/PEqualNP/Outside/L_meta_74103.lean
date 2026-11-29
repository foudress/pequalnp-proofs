import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74103

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.or, [16, 5]⟩,
    ⟨GateOp.and, [15, 14]⟩,
    ⟨GateOp.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_74103

open PEqualNP.Outside.L_meta_74103 in
theorem PEqualNP.Outside.L_meta_74103 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983713 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
