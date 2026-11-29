import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68070

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [18, 2]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [15, 0]⟩,
    ⟨GateOp.or, [22, 2]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 24]⟩], 27⟩

end PEqualNP.Outside.L_meta_68070

open PEqualNP.Outside.L_meta_68070 in
theorem PEqualNP.Outside.L_meta_68070 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38712609083 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
