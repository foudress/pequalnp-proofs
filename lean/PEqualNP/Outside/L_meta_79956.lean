import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79956

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.and, [17, 11]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [19, 6]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [5, 21]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_79956

open PEqualNP.Outside.L_meta_79956 in
theorem PEqualNP.Outside.L_meta_79956 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13346512992 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
