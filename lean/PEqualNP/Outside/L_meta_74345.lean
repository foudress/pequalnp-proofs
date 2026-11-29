import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74345

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [10, 3]⟩,
    ⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.or, [4, 14]⟩,
    ⟨GateOp.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_74345

open PEqualNP.Outside.L_meta_74345 in
theorem PEqualNP.Outside.L_meta_74345 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742433 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
