import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68822

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [22, 17]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 10]⟩,
    ⟨GateOp.or, [25, 21]⟩], 26⟩

end PEqualNP.Outside.L_meta_68822

open PEqualNP.Outside.L_meta_68822 in
theorem PEqualNP.Outside.L_meta_68822 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20811843024 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
