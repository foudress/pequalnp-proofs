import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70100

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.and, [10, 6]⟩,
    ⟨GateOp.or, [14, 12]⟩,
    ⟨GateOp.and, [8, 13]⟩,
    ⟨GateOp.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70100

open PEqualNP.Outside.L_meta_70100 in
theorem PEqualNP.Outside.L_meta_70100 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9741539 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
