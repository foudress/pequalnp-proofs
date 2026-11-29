import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68740

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.or, [18, 4]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [22, 2]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [23, 24]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.or, [16, 21]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 26]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_68740

open PEqualNP.Outside.L_meta_68740 in
theorem PEqualNP.Outside.L_meta_68740 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21257772020 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
