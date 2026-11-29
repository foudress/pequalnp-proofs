import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69074

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.or, [15, 12]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.and, [12, 9]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 11]⟩], 26⟩

end PEqualNP.Outside.L_meta_69074

open PEqualNP.Outside.L_meta_69074 in
theorem PEqualNP.Outside.L_meta_69074 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47991909669 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
