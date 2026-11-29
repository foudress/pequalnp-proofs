import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70128

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.or, [11, 2]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.and, [16, 13]⟩,
    ⟨GateOp.or, [18, 15]⟩,
    ⟨GateOp.and, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70128

open PEqualNP.Outside.L_meta_70128 in
theorem PEqualNP.Outside.L_meta_70128 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788068 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
