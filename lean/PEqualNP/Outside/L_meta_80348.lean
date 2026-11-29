import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80348

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [21, 9]⟩,
    ⟨GateOp.and, [20, 22]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [0, 24]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80348

open PEqualNP.Outside.L_meta_80348 in
theorem PEqualNP.Outside.L_meta_80348 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32642353093 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
