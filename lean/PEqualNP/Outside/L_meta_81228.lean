import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81228

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.and, [12, 8]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.or, [16, 21]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_81228

open PEqualNP.Outside.L_meta_81228 in
theorem PEqualNP.Outside.L_meta_81228 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32131164144 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
