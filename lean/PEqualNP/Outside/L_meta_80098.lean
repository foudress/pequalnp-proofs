import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80098

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.or, [6, 13]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.and, [4, 13]⟩,
    ⟨GateOp.and, [5, 17]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [21, 20]⟩], 22⟩

end PEqualNP.Outside.L_meta_80098

open PEqualNP.Outside.L_meta_80098 in
theorem PEqualNP.Outside.L_meta_80098 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6912333661 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
