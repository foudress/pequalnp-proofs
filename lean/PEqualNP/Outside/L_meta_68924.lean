import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68924

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [4, 12]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.and, [14, 9]⟩,
    ⟨GateOp.and, [15, 10]⟩,
    ⟨GateOp.or, [6, 17]⟩,
    ⟨GateOp.or, [21, 18]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_68924

open PEqualNP.Outside.L_meta_68924 in
theorem PEqualNP.Outside.L_meta_68924 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10029609059 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
