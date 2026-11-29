import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68910

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [21, 7]⟩,
    ⟨GateOp.and, [4, 11]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_68910

open PEqualNP.Outside.L_meta_68910 in
theorem PEqualNP.Outside.L_meta_68910 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32078712993 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
