import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69984

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.and, [3, 13]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.and, [17, 6]⟩,
    ⟨GateOp.or, [18, 16]⟩], 19⟩

end PEqualNP.Outside.L_meta_69984

open PEqualNP.Outside.L_meta_69984 in
theorem PEqualNP.Outside.L_meta_69984 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9670722 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
