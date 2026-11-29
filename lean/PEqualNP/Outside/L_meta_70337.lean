import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70337

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [13, 12]⟩], 14⟩

end PEqualNP.Outside.L_meta_70337

open PEqualNP.Outside.L_meta_70337 in
theorem PEqualNP.Outside.L_meta_70337 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15828001 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
