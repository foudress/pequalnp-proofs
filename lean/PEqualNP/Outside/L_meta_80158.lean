import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80158

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [17, 5]⟩,
    ⟨GateOp.or, [1, 13]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.and, [15, 6]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.and, [12, 8]⟩,
    ⟨GateOp.and, [18, 9]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [21, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80158

open PEqualNP.Outside.L_meta_80158 in
theorem PEqualNP.Outside.L_meta_80158 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15163145737 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
