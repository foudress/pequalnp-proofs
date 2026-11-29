import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73617

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.and, [11, 13]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [17, 6]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.or, [21, 16]⟩,
    ⟨GateOp.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_73617

open PEqualNP.Outside.L_meta_73617 in
theorem PEqualNP.Outside.L_meta_73617 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620392 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
