import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80844

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.and, [12, 9]⟩,
    ⟨GateOp.and, [17, 10]⟩,
    ⟨GateOp.and, [13, 11]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_80844

open PEqualNP.Outside.L_meta_80844 in
theorem PEqualNP.Outside.L_meta_80844 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42135803255 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
