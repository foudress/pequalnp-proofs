import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74349

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.and, [12, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_74349

open PEqualNP.Outside.L_meta_74349 in
theorem PEqualNP.Outside.L_meta_74349 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742499 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
