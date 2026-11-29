import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80372

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [23, 9]⟩,
    ⟨GateOp.and, [2, 24]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [26, 27]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [29, 22]⟩,
    ⟨GateOp.or, [30, 25]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80372

open PEqualNP.Outside.L_meta_80372 in
theorem PEqualNP.Outside.L_meta_80372 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59815610083 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
