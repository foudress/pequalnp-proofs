import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70334

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.or, [14, 5]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_70334

open PEqualNP.Outside.L_meta_70334 in
theorem PEqualNP.Outside.L_meta_70334 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15795233 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
