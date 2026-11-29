import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74475

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.and, [17, 15]⟩,
    ⟨GateOp.or, [18, 14]⟩], 19⟩

end PEqualNP.Outside.L_meta_74475

open PEqualNP.Outside.L_meta_74475 in
theorem PEqualNP.Outside.L_meta_74475 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33072359 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
