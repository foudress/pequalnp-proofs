import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67942

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [14, 12]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.and, [15, 9]⟩,
    ⟨GateOp.and, [17, 10]⟩,
    ⟨GateOp.and, [4, 11]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_67942

open PEqualNP.Outside.L_meta_67942 in
theorem PEqualNP.Outside.L_meta_67942 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5057401621 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
