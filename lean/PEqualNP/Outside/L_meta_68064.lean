import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68064

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [20, 7]⟩,
    ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.and, [5, 9]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_68064

open PEqualNP.Outside.L_meta_68064 in
theorem PEqualNP.Outside.L_meta_68064 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14055470146 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
