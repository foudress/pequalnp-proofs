import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68990

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.and, [18, 9]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.or, [20, 3]⟩,
    ⟨GateOp.and, [21, 10]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_68990

open PEqualNP.Outside.L_meta_68990 in
theorem PEqualNP.Outside.L_meta_68990 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10121253938 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
