import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70063

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [16, 15]⟩,
    ⟨GateOp.and, [17, 13]⟩,
    ⟨GateOp.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70063

open PEqualNP.Outside.L_meta_70063 in
theorem PEqualNP.Outside.L_meta_70063 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9738403 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
