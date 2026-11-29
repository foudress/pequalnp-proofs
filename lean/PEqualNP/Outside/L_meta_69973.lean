import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69973

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [16, 13]⟩,
    ⟨GateOp.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_69973

open PEqualNP.Outside.L_meta_69973 in
theorem PEqualNP.Outside.L_meta_69973 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9668674 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
