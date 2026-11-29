import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68756

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [17, 9]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.and, [19, 10]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.and, [21, 11]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [23, 8]⟩,
    ⟨GateOp.or, [24, 18]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 22]⟩], 27⟩

end PEqualNP.Outside.L_meta_68756

open PEqualNP.Outside.L_meta_68756 in
theorem PEqualNP.Outside.L_meta_68756 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66013905316 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
