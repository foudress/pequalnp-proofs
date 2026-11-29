import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70095

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [11, 13]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70095

open PEqualNP.Outside.L_meta_70095 in
theorem PEqualNP.Outside.L_meta_70095 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9740519 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
