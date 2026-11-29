import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68048

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [13, 12]⟩,
    ⟨GateOp.or, [7, 12]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.and, [3, 14]⟩,
    ⟨GateOp.and, [4, 15]⟩,
    ⟨GateOp.and, [5, 16]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.or, [21, 18]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_68048

open PEqualNP.Outside.L_meta_68048 in
theorem PEqualNP.Outside.L_meta_68048 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25899298824 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
