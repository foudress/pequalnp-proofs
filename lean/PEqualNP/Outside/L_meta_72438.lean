import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72438

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [10, 3]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [9, 4]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_72438

open PEqualNP.Outside.L_meta_72438 in
theorem PEqualNP.Outside.L_meta_72438 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616161 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
