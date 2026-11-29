import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81100

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [14, 1]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.or, [19, 2]⟩,
    ⟨GateOp.and, [21, 10]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [23, 2]⟩,
    ⟨GateOp.and, [24, 11]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [26, 18]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_81100

open PEqualNP.Outside.L_meta_81100 in
theorem PEqualNP.Outside.L_meta_81100 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6878070434 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
