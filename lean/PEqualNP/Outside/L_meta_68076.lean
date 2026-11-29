import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68076

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.or, [15, 11]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_68076

open PEqualNP.Outside.L_meta_68076 in
theorem PEqualNP.Outside.L_meta_68076 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4441784148 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
