import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68660

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [16, 9]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [20, 7]⟩,
    ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [23, 10]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [26, 19]⟩,
    ⟨GateOp.or, [27, 3]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_68660

open PEqualNP.Outside.L_meta_68660 in
theorem PEqualNP.Outside.L_meta_68660 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33420190529 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
