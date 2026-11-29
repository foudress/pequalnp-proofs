import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76279

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_76279

open PEqualNP.Outside.L_meta_76279 in
theorem PEqualNP.Outside.L_meta_76279 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41063150609 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
