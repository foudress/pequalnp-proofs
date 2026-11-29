import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69937

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.and, [14, 12]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.and, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_69937

open PEqualNP.Outside.L_meta_69937 in
theorem PEqualNP.Outside.L_meta_69937 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9636929 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
