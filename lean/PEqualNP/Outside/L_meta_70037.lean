import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70037

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.or, [3, 14]⟩,
    ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.and, [11, 15]⟩,
    ⟨GateOp.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70037

open PEqualNP.Outside.L_meta_70037 in
theorem PEqualNP.Outside.L_meta_70037 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9705667 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
