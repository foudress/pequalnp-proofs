import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80208

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [0, 13]⟩,
    ⟨GateOp.or, [1, 12]⟩,
    ⟨GateOp.or, [4, 14]⟩,
    ⟨GateOp.or, [5, 14]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [16, 10]⟩,
    ⟨GateOp.and, [17, 11]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 9]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩], 27⟩

end PEqualNP.Outside.L_meta_80208

open PEqualNP.Outside.L_meta_80208 in
theorem PEqualNP.Outside.L_meta_80208 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43405774524 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
