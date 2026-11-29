import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74629

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [10, 8]⟩,
    ⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [13, 9]⟩,
    ⟨GateOp.or, [14, 12]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.or, [17, 4]⟩], 18⟩

end PEqualNP.Outside.L_meta_74629

open PEqualNP.Outside.L_meta_74629 in
theorem PEqualNP.Outside.L_meta_74629 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33283567 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
