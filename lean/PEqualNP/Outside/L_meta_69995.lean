import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69995

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.or, [13, 12]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_69995

open PEqualNP.Outside.L_meta_69995 in
theorem PEqualNP.Outside.L_meta_69995 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672737 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
