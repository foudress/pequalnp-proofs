import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69964

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [12, 4]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_69964

open PEqualNP.Outside.L_meta_69964 in
theorem PEqualNP.Outside.L_meta_69964 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640130 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
