import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74411

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [14, 6]⟩,
    ⟨GateOp.and, [2, 15]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [19, 18]⟩,
    ⟨GateOp.or, [20, 4]⟩], 21⟩

end PEqualNP.Outside.L_meta_74411

open PEqualNP.Outside.L_meta_74411 in
theorem PEqualNP.Outside.L_meta_74411 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32943335 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
