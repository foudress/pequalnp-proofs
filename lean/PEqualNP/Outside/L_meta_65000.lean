import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65000

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [1, 9]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.or, [1, 15]⟩,
    ⟨GateOp.and, [10, 16]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.and, [11, 18]⟩,
    ⟨GateOp.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_65000

open PEqualNP.Outside.L_meta_65000 in
theorem PEqualNP.Outside.L_meta_65000 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366950 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
