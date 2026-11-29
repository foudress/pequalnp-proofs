import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74319

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [4, 12]⟩,
    ⟨GateOp.and, [11, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_74319

open PEqualNP.Outside.L_meta_74319 in
theorem PEqualNP.Outside.L_meta_74319 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32605217 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
