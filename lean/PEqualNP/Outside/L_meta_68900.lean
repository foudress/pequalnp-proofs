import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68900

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [17, 1]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.and, [24, 10]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_68900

open PEqualNP.Outside.L_meta_68900 in
theorem PEqualNP.Outside.L_meta_68900 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28753664702 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
