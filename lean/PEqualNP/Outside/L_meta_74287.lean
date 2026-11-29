import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74287

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [11, 7]⟩,
    ⟨GateOp.and, [12, 8]⟩,
    ⟨GateOp.and, [14, 9]⟩,
    ⟨GateOp.or, [15, 16]⟩,
    ⟨GateOp.or, [19, 17]⟩,
    ⟨GateOp.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_74287

open PEqualNP.Outside.L_meta_74287 in
theorem PEqualNP.Outside.L_meta_74287 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29085167 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
