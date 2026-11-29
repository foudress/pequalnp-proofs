import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70201

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [18, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_70201

open PEqualNP.Outside.L_meta_70201 in
theorem PEqualNP.Outside.L_meta_70201 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771040 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
