import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67286

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.or, [19, 3]⟩,
    ⟨GateOp.and, [21, 10]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [23, 2]⟩,
    ⟨GateOp.or, [24, 3]⟩,
    ⟨GateOp.and, [25, 11]⟩,
    ⟨GateOp.or, [15, 16]⟩,
    ⟨GateOp.or, [27, 18]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 22]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_67286

open PEqualNP.Outside.L_meta_67286 in
theorem PEqualNP.Outside.L_meta_67286 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60227471207 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
