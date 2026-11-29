import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68834

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.or, [16, 12]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.and, [3, 12]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 5]⟩], 28⟩

end PEqualNP.Outside.L_meta_68834

open PEqualNP.Outside.L_meta_68834 in
theorem PEqualNP.Outside.L_meta_68834 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68318557780 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
