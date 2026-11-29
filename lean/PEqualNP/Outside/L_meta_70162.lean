import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70162

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.and, [10, 7]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [8, 4]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_70162

open PEqualNP.Outside.L_meta_70162 in
theorem PEqualNP.Outside.L_meta_70162 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767907 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
