import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72442

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [11, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_72442

open PEqualNP.Outside.L_meta_72442 in
theorem PEqualNP.Outside.L_meta_72442 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616167 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
