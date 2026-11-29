import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80868

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [5, 19]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_80868

open PEqualNP.Outside.L_meta_80868 in
theorem PEqualNP.Outside.L_meta_80868 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48473654614 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
