import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69016

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [3, 12]⟩,
    ⟨GateOp.or, [4, 12]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.and, [13, 17]⟩,
    ⟨GateOp.and, [14, 8]⟩,
    ⟨GateOp.and, [15, 9]⟩,
    ⟨GateOp.and, [16, 11]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_69016

open PEqualNP.Outside.L_meta_69016 in
theorem PEqualNP.Outside.L_meta_69016 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8662017504 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
