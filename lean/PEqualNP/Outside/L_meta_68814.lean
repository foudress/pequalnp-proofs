import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68814

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.or, [15, 11]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [7, 13]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.and, [5, 19]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_68814

open PEqualNP.Outside.L_meta_68814 in
theorem PEqualNP.Outside.L_meta_68814 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27362750466 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
