import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67748

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [21, 10]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [23, 17]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_67748

open PEqualNP.Outside.L_meta_67748 in
theorem PEqualNP.Outside.L_meta_67748 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43228886313 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
