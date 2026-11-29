import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68986

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [20, 7]⟩,
    ⟨GateOp.or, [22, 8]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.or, [25, 18]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_68986

open PEqualNP.Outside.L_meta_68986 in
theorem PEqualNP.Outside.L_meta_68986 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53548946731 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
