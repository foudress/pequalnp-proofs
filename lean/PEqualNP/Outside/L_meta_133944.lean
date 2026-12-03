import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133944

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.or, [3, 11]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [9, 13]⟩,
    ⟨GateOp.or, [15, 14]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [18, 14]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.and, [20, 19]⟩], 21⟩

end PEqualNP.Outside.L_meta_133944

open PEqualNP.Outside.L_meta_133944 in
theorem PEqualNP.Outside.L_meta_133944 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560289 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
