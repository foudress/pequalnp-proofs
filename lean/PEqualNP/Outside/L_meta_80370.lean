import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80370

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [13, 1]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.and, [16, 9]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [22, 5]⟩,
    ⟨GateOp.and, [23, 10]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [25, 3]⟩,
    ⟨GateOp.and, [26, 11]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 21]⟩,
    ⟨GateOp.or, [30, 24]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80370

open PEqualNP.Outside.L_meta_80370 in
theorem PEqualNP.Outside.L_meta_80370 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51907425205 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
