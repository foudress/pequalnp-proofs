import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69815

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.and, [10, 7]⟩,
    ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_69815

open PEqualNP.Outside.L_meta_69815 in
theorem PEqualNP.Outside.L_meta_69815 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7572577 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
