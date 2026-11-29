import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73627

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.or, [11, 3]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [18, 2]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [22, 20]⟩,
    ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_73627

open PEqualNP.Outside.L_meta_73627 in
theorem PEqualNP.Outside.L_meta_73627 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621415 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
