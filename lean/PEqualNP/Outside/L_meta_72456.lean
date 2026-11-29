import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72456

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.or, [3, 11]⟩,
    ⟨GateOp.or, [8, 4]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [5, 15]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_72456

open PEqualNP.Outside.L_meta_72456 in
theorem PEqualNP.Outside.L_meta_72456 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618209 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
