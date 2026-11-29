import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74663

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_74663

open PEqualNP.Outside.L_meta_74663 in
theorem PEqualNP.Outside.L_meta_74663 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33537255 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
