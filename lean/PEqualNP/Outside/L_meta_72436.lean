import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72436

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [0, 11]⟩,
    ⟨GateOp.or, [1, 11]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [5, 14]⟩,
    ⟨GateOp.or, [18, 15]⟩,
    ⟨GateOp.or, [19, 16]⟩,
    ⟨GateOp.or, [20, 17]⟩], 21⟩

end PEqualNP.Outside.L_meta_72436

open PEqualNP.Outside.L_meta_72436 in
theorem PEqualNP.Outside.L_meta_72436 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616099 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
