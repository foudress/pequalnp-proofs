import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62034

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [10, 4]⟩,
    ⟨GateOp.or, [5, 15]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.or, [16, 6]⟩,
    ⟨GateOp.or, [9, 15]⟩,
    ⟨GateOp.or, [21, 19]⟩,
    ⟨GateOp.and, [18, 20]⟩,
    ⟨GateOp.or, [23, 17]⟩,
    ⟨GateOp.and, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_62034

open PEqualNP.Outside.L_meta_62034 in
theorem PEqualNP.Outside.L_meta_62034 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1799365702 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
