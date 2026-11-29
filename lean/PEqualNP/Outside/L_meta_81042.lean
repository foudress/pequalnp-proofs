import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81042

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [6, 13]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.and, [5, 12]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 4]⟩,
    ⟨GateOp.or, [25, 21]⟩], 26⟩

end PEqualNP.Outside.L_meta_81042

open PEqualNP.Outside.L_meta_81042 in
theorem PEqualNP.Outside.L_meta_81042 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37565391591 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
