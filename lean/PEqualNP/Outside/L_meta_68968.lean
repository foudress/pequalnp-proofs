import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68968

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.or, [14, 0]⟩,
    ⟨GateOp.or, [16, 5]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [19, 2]⟩,
    ⟨GateOp.or, [20, 3]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [20, 5]⟩,
    ⟨GateOp.and, [23, 10]⟩,
    ⟨GateOp.or, [19, 1]⟩,
    ⟨GateOp.and, [25, 11]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [27, 18]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_68968

open PEqualNP.Outside.L_meta_68968 in
theorem PEqualNP.Outside.L_meta_68968 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23491877308 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
