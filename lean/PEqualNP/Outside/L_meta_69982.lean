import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69982

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [15, 12]⟩,
    ⟨GateOp.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_69982

open PEqualNP.Outside.L_meta_69982 in
theorem PEqualNP.Outside.L_meta_69982 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669731 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
