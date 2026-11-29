import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80012

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [16, 13]⟩,
    ⟨GateOp.or, [3, 12]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.and, [15, 9]⟩,
    ⟨GateOp.and, [17, 10]⟩,
    ⟨GateOp.and, [18, 11]⟩,
    ⟨GateOp.or, [6, 19]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_80012

open PEqualNP.Outside.L_meta_80012 in
theorem PEqualNP.Outside.L_meta_80012 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47041606721 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
