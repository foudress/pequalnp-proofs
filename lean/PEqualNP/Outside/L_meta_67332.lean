import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67332

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.or, [1, 11]⟩,
    ⟨GateOp.or, [5, 15]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.and, [17, 16]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [7, 19]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.and, [22, 21]⟩,
    ⟨GateOp.or, [20, 23]⟩,
    ⟨GateOp.or, [24, 18]⟩], 25⟩

end PEqualNP.Outside.L_meta_67332

open PEqualNP.Outside.L_meta_67332 in
theorem PEqualNP.Outside.L_meta_67332 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14126818152 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
