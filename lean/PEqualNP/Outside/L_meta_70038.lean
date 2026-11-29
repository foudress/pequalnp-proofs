import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70038

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.and, [8, 12]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_70038

open PEqualNP.Outside.L_meta_70038 in
theorem PEqualNP.Outside.L_meta_70038 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706529 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
