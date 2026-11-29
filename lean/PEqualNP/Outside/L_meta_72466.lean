import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72466

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.and, [16, 13]⟩,
    ⟨GateOp.or, [5, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_72466

open PEqualNP.Outside.L_meta_72466 in
theorem PEqualNP.Outside.L_meta_72466 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618273 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
