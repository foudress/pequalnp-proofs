import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68644

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.or, [21, 11]⟩,
    ⟨GateOp.and, [20, 22]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [24, 17]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_68644

open PEqualNP.Outside.L_meta_68644 in
theorem PEqualNP.Outside.L_meta_68644 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55618900140 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
