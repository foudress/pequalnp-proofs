import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68716

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [13, 5]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [17, 4]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [21, 2]⟩,
    ⟨GateOp.or, [22, 4]⟩,
    ⟨GateOp.and, [23, 10]⟩,
    ⟨GateOp.or, [22, 0]⟩,
    ⟨GateOp.and, [25, 11]⟩,
    ⟨GateOp.or, [15, 16]⟩,
    ⟨GateOp.or, [27, 18]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_68716

open PEqualNP.Outside.L_meta_68716 in
theorem PEqualNP.Outside.L_meta_68716 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64830775151 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
