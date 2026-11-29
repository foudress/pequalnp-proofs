import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80806

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [13, 1]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [21, 2]⟩,
    ⟨GateOp.and, [22, 9]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [24, 10]⟩,
    ⟨GateOp.or, [21, 0]⟩,
    ⟨GateOp.or, [26, 4]⟩,
    ⟨GateOp.and, [27, 11]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [29, 20]⟩,
    ⟨GateOp.or, [30, 23]⟩,
    ⟨GateOp.or, [31, 25]⟩,
    ⟨GateOp.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_80806

open PEqualNP.Outside.L_meta_80806 in
theorem PEqualNP.Outside.L_meta_80806 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8182164151 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
