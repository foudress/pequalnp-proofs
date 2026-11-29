import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68398

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [14, 11]⟩,
    ⟨GateOp.or, [15, 12]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.and, [0, 16]⟩,
    ⟨GateOp.and, [13, 17]⟩,
    ⟨GateOp.and, [2, 10]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.and, [4, 11]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_68398

open PEqualNP.Outside.L_meta_68398 in
theorem PEqualNP.Outside.L_meta_68398 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24161355183 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
