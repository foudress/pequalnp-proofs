import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74163

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.or, [16, 9]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [21, 20]⟩], 22⟩

end PEqualNP.Outside.L_meta_74163

open PEqualNP.Outside.L_meta_74163 in
theorem PEqualNP.Outside.L_meta_74163 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983919 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
