import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68534

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [21, 7]⟩,
    ⟨GateOp.and, [20, 22]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [24, 10]⟩,
    ⟨GateOp.and, [1, 25]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_68534

open PEqualNP.Outside.L_meta_68534 in
theorem PEqualNP.Outside.L_meta_68534 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29319540271 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
