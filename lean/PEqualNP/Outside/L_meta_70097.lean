import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70097

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [11, 8]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_70097

open PEqualNP.Outside.L_meta_70097 in
theorem PEqualNP.Outside.L_meta_70097 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9741536 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
