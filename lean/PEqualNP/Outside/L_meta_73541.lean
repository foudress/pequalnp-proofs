import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73541

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [10, 8]⟩,
    ⟨GateOp.and, [11, 9]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [12, 7]⟩,
    ⟨GateOp.or, [16, 15]⟩,
    ⟨GateOp.not, [17]⟩,
    ⟨GateOp.or, [13, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_73541

open PEqualNP.Outside.L_meta_73541 in
theorem PEqualNP.Outside.L_meta_73541 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755559 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
