import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68810

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [16, 12]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [22, 10]⟩,
    ⟨GateOp.and, [5, 23]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_68810

open PEqualNP.Outside.L_meta_68810 in
theorem PEqualNP.Outside.L_meta_68810 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60238940269 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
