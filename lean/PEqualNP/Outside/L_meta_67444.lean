import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67444

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.and, [14, 8]⟩,
    ⟨GateOp.or, [14, 0]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.and, [17, 9]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [19, 1]⟩,
    ⟨GateOp.or, [20, 2]⟩,
    ⟨GateOp.and, [21, 10]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [25, 15]⟩,
    ⟨GateOp.or, [26, 18]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_67444

open PEqualNP.Outside.L_meta_67444 in
theorem PEqualNP.Outside.L_meta_67444 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50905819066 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
