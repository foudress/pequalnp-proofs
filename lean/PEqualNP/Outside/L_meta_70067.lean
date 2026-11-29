import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70067

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [12, 10]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.and, [15, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_70067

open PEqualNP.Outside.L_meta_70067 in
theorem PEqualNP.Outside.L_meta_70067 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9738438 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
