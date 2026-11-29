import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68918

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.and, [14, 17]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.and, [3, 12]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [22, 20]⟩,
    ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_68918

open PEqualNP.Outside.L_meta_68918 in
theorem PEqualNP.Outside.L_meta_68918 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8264911623 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
