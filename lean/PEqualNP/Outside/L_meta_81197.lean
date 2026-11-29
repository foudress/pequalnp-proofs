import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81197

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [16, 9]⟩,
    ⟨GateOp.and, [0, 17]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [19, 9]⟩,
    ⟨GateOp.and, [2, 20]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [22, 7]⟩,
    ⟨GateOp.and, [5, 23]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [1, 25]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 26]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_81197

open PEqualNP.Outside.L_meta_81197 in
theorem PEqualNP.Outside.L_meta_81197 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7993665708 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
