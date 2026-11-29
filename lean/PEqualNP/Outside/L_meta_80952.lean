import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80952

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [17, 12]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [13, 19]⟩,
    ⟨GateOp.and, [12, 7]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.and, [16, 10]⟩,
    ⟨GateOp.and, [18, 11]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80952

open PEqualNP.Outside.L_meta_80952 in
theorem PEqualNP.Outside.L_meta_80952 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10661940212 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
