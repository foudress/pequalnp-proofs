import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70258

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [7, 10]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [8, 10]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [15, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_70258

open PEqualNP.Outside.L_meta_70258 in
theorem PEqualNP.Outside.L_meta_70258 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11902183 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
