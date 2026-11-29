import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81008

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [12, 8]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [16, 14]⟩,
    ⟨GateOp.or, [20, 18]⟩,
    ⟨GateOp.and, [17, 21]⟩,
    ⟨GateOp.or, [13, 22]⟩,
    ⟨GateOp.or, [23, 19]⟩], 24⟩

end PEqualNP.Outside.L_meta_81008

open PEqualNP.Outside.L_meta_81008 in
theorem PEqualNP.Outside.L_meta_81008 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21156086066 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
