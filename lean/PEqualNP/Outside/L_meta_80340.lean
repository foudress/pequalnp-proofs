import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80340

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.or, [1, 13]⟩,
    ⟨GateOp.or, [4, 13]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.and, [16, 10]⟩,
    ⟨GateOp.and, [17, 11]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [23, 8]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩], 27⟩

end PEqualNP.Outside.L_meta_80340

open PEqualNP.Outside.L_meta_80340 in
theorem PEqualNP.Outside.L_meta_80340 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56486479623 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
