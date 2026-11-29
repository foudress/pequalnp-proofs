import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70130

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [13, 12]⟩,
    ⟨GateOp.and, [15, 12]⟩,
    ⟨GateOp.or, [17, 14]⟩,
    ⟨GateOp.and, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70130

open PEqualNP.Outside.L_meta_70130 in
theorem PEqualNP.Outside.L_meta_70130 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788071 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
