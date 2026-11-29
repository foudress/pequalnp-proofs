import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74695

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [16, 17]⟩,
    ⟨GateOp.or, [18, 13]⟩], 19⟩

end PEqualNP.Outside.L_meta_74695

open PEqualNP.Outside.L_meta_74695 in
theorem PEqualNP.Outside.L_meta_74695 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33554159 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
