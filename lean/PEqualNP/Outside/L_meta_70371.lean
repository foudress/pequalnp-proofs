import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70371

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [3, 13]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [4, 15]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_70371

open PEqualNP.Outside.L_meta_70371 in
theorem PEqualNP.Outside.L_meta_70371 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15961184 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
