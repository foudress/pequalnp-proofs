import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68288

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.and, [21, 10]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [23, 17]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 11]⟩], 27⟩

end PEqualNP.Outside.L_meta_68288

open PEqualNP.Outside.L_meta_68288 in
theorem PEqualNP.Outside.L_meta_68288 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54654031934 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
