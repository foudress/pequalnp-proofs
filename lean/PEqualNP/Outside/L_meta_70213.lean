import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70213

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [10, 4]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [15, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_70213

open PEqualNP.Outside.L_meta_70213 in
theorem PEqualNP.Outside.L_meta_70213 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771111 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
