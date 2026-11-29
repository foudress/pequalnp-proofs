import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80442

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.or, [15, 12]⟩,
    ⟨GateOp.or, [7, 14]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [16, 5]⟩,
    ⟨GateOp.or, [17, 11]⟩,
    ⟨GateOp.and, [20, 19]⟩,
    ⟨GateOp.or, [13, 21]⟩,
    ⟨GateOp.and, [18, 22]⟩,
    ⟨GateOp.or, [1, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_80442

open PEqualNP.Outside.L_meta_80442 in
theorem PEqualNP.Outside.L_meta_80442 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8729710586 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
