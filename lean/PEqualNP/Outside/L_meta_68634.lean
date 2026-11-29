import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68634

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [20, 3]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [0, 24]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [5, 26]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_68634

open PEqualNP.Outside.L_meta_68634 in
theorem PEqualNP.Outside.L_meta_68634 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49144438242 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
