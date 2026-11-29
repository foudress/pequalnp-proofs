import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70328

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.and, [2, 14]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [21, 17]⟩,
    ⟨GateOp.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_70328

open PEqualNP.Outside.L_meta_70328 in
theorem PEqualNP.Outside.L_meta_70328 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117536 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
