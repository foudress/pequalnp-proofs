import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69802

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [10, 4]⟩,
    ⟨GateOp.and, [6, 12]⟩,
    ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.and, [7, 11]⟩,
    ⟨GateOp.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_69802

open PEqualNP.Outside.L_meta_69802 in
theorem PEqualNP.Outside.L_meta_69802 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7509091 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
