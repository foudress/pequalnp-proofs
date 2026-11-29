import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80156

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [17, 8]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [26, 19]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_80156

open PEqualNP.Outside.L_meta_80156 in
theorem PEqualNP.Outside.L_meta_80156 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49142977811 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
