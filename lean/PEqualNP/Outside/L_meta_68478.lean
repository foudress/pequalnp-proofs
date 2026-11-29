import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68478

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [16, 8]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [16, 9]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.and, [5, 21]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [23, 18]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_68478

open PEqualNP.Outside.L_meta_68478 in
theorem PEqualNP.Outside.L_meta_68478 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46181798674 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
