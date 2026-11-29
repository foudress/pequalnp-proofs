import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68826

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.and, [17, 9]⟩,
    ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.or, [23, 21]⟩,
    ⟨GateOp.or, [24, 22]⟩,
    ⟨GateOp.or, [25, 10]⟩], 26⟩

end PEqualNP.Outside.L_meta_68826

open PEqualNP.Outside.L_meta_68826 in
theorem PEqualNP.Outside.L_meta_68826 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64742970521 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
