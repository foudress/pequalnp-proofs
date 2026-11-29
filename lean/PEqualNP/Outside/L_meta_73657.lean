import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73657

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.and, [11, 15]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.or, [21, 19]⟩,
    ⟨GateOp.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_73657

open PEqualNP.Outside.L_meta_73657 in
theorem PEqualNP.Outside.L_meta_73657 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25842287 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
