import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68390

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [19, 8]⟩,
    ⟨GateOp.and, [18, 20]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [17, 21]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_68390

open PEqualNP.Outside.L_meta_68390 in
theorem PEqualNP.Outside.L_meta_68390 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24655658225 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
