import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80888

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.or, [0, 13]⟩,
    ⟨GateOp.or, [4, 12]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.and, [14, 19]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.and, [17, 9]⟩,
    ⟨GateOp.and, [18, 10]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80888

open PEqualNP.Outside.L_meta_80888 in
theorem PEqualNP.Outside.L_meta_80888 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30145984714 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
