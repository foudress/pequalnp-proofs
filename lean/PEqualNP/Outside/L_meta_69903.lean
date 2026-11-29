import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69903

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.and, [8, 12]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.and, [15, 10]⟩,
    ⟨GateOp.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_69903

open PEqualNP.Outside.L_meta_69903 in
theorem PEqualNP.Outside.L_meta_69903 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8657953 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
