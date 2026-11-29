import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67874

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [23, 9]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [26, 2]⟩,
    ⟨GateOp.or, [27, 19]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_67874

open PEqualNP.Outside.L_meta_67874 in
theorem PEqualNP.Outside.L_meta_67874 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28830594340 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
