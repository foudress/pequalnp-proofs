import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69941

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [1, 12]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.and, [13, 10]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_69941

open PEqualNP.Outside.L_meta_69941 in
theorem PEqualNP.Outside.L_meta_69941 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9637953 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
