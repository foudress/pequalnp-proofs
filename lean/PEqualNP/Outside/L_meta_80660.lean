import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80660

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.and, [12, 16]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.or, [19, 9]⟩,
    ⟨GateOp.and, [1, 20]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [22, 8]⟩,
    ⟨GateOp.and, [2, 23]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.or, [25, 9]⟩,
    ⟨GateOp.and, [3, 26]⟩,
    ⟨GateOp.and, [5, 19]⟩,
    ⟨GateOp.or, [17, 21]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 27]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80660

open PEqualNP.Outside.L_meta_80660 in
theorem PEqualNP.Outside.L_meta_80660 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23600191358 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
