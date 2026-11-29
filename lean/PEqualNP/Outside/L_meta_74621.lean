import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74621

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.and, [11, 8]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.or, [17, 4]⟩], 18⟩

end PEqualNP.Outside.L_meta_74621

open PEqualNP.Outside.L_meta_74621 in
theorem PEqualNP.Outside.L_meta_74621 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275375 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
