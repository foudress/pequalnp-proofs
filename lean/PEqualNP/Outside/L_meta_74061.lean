import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74061

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.and, [11, 5]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.or, [13, 0]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [20, 3]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [23, 17]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_74061

open PEqualNP.Outside.L_meta_74061 in
theorem PEqualNP.Outside.L_meta_74061 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955213 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
