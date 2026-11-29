import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81223

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.or, [17, 14]⟩,
    ⟨GateOp.or, [7, 13]⟩,
    ⟨GateOp.and, [0, 16]⟩,
    ⟨GateOp.and, [1, 18]⟩,
    ⟨GateOp.and, [15, 19]⟩,
    ⟨GateOp.and, [3, 14]⟩,
    ⟨GateOp.and, [4, 13]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_81223

open PEqualNP.Outside.L_meta_81223 in
theorem PEqualNP.Outside.L_meta_81223 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58855483333 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
