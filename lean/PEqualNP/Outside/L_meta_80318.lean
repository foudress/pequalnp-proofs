import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80318

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [12, 16]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [19, 11]⟩,
    ⟨GateOp.and, [18, 20]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [22, 8]⟩,
    ⟨GateOp.and, [3, 23]⟩,
    ⟨GateOp.or, [23, 9]⟩,
    ⟨GateOp.or, [25, 10]⟩,
    ⟨GateOp.and, [5, 26]⟩,
    ⟨GateOp.or, [17, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 27]⟩], 30⟩

end PEqualNP.Outside.L_meta_80318

open PEqualNP.Outside.L_meta_80318 in
theorem PEqualNP.Outside.L_meta_80318 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67471366111 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
