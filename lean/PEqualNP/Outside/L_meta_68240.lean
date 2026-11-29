import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68240

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.or, [22, 9]⟩,
    ⟨GateOp.and, [5, 23]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_68240

open PEqualNP.Outside.L_meta_68240 in
theorem PEqualNP.Outside.L_meta_68240 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49512325592 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
