import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67678

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.and, [18, 7]⟩,
    ⟨GateOp.and, [13, 8]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_67678

open PEqualNP.Outside.L_meta_67678 in
theorem PEqualNP.Outside.L_meta_67678 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31331459951 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
