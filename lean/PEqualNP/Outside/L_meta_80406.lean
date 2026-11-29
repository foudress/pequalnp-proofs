import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80406

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_80406

open PEqualNP.Outside.L_meta_80406 in
theorem PEqualNP.Outside.L_meta_80406 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4055833707 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
