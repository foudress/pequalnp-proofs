import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76468

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [15, 13]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.or, [0, 19]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_76468

open PEqualNP.Outside.L_meta_76468 in
theorem PEqualNP.Outside.L_meta_76468 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17470979775 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
