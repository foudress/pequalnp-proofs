import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80810

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [13, 1]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.or, [20, 3]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [23, 10]⟩,
    ⟨GateOp.or, [12, 17]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80810

open PEqualNP.Outside.L_meta_80810 in
theorem PEqualNP.Outside.L_meta_80810 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51370703343 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
