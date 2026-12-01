import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124648

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.or, [11, 2]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_124648

open PEqualNP.Outside.L_meta_124648 in
theorem PEqualNP.Outside.L_meta_124648 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559267 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
