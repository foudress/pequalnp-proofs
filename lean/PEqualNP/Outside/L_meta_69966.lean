import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69966

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.or, [10, 4]⟩,
    ⟨GateOp.and, [11, 4]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.and, [14, 12]⟩], 15⟩

end PEqualNP.Outside.L_meta_69966

open PEqualNP.Outside.L_meta_69966 in
theorem PEqualNP.Outside.L_meta_69966 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640134 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
