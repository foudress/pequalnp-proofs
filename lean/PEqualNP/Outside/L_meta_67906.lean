import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67906

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [19, 6]⟩,
    ⟨GateOp.or, [21, 8]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.and, [5, 13]⟩,
    ⟨GateOp.or, [12, 16]⟩,
    ⟨GateOp.or, [25, 18]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_67906

open PEqualNP.Outside.L_meta_67906 in
theorem PEqualNP.Outside.L_meta_67906 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39045500704 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
