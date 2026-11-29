import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80016

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.and, [17, 6]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [19, 9]⟩,
    ⟨GateOp.and, [0, 20]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.or, [14, 18]⟩,
    ⟨GateOp.or, [23, 21]⟩,
    ⟨GateOp.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_80016

open PEqualNP.Outside.L_meta_80016 in
theorem PEqualNP.Outside.L_meta_80016 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39749828700 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
